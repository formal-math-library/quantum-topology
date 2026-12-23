/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.Morphisms.Birational
import Canon.Lemmas.FurtherNotions.BirationalMorphism
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for birational morphisms

Isomorphisms, dense open immersions, the normalisation of the cuspidal cubic and the charts of a
blow-up are birational, and so are compositions.  A morphism of degree two, and a scheme with a
further component over the target, are not.
-/

namespace AlgebraicGeometry.BirationalMorphismTests

open CategoryTheory Limits

universe u

/-- An isomorphism is birational. -/
theorem isBirational_of_iso {X Y : Scheme.{u}} (f : X ≅ Y) : Scheme.Hom.IsBirational f.hom :=
  ⟨⊤, dense_univ, dense_univ, inferInstance⟩

/-- The inclusion of a dense open subscheme is birational. -/
theorem isBirational_opens_ι {X : Scheme.{u}} (U : X.Opens) (hU : Dense (U : Set X)) :
    Scheme.Hom.IsBirational U.ι := by
  refine ⟨U, hU, by rw [Scheme.Opens.ι_preimage_self]; exact dense_univ, ?_⟩
  have : IsIso (U.ι ⁻¹ᵁ U).ι := by
    rw [Scheme.Opens.ι_preimage_self]; exact U.toScheme.topIso.isIso_hom
  have h : (U.ι ∣_ U) ≫ U.ι = (U.ι ⁻¹ᵁ U).ι ≫ U.ι := morphismRestrict_ι U.ι U
  rw [cancel_mono] at h
  rw [h]; infer_instance

/-- The normalisation `𝔸¹ → Spec k[t², t³]` of the cuspidal cubic is birational, and is not an
isomorphism. -/
theorem isBirational_normalisation (k : Type u) [Field k] :
    let f := Spec.map (CommRingCat.ofHom
      (algebraMap (Algebra.adjoin k {(Polynomial.X : Polynomial k) ^ 2, Polynomial.X ^ 3})
        (Polynomial k)))
    f.IsBirational ∧ ¬ IsIso f :=
  ⟨FurtherNotions.BirationalMorphism.isBirational_normalisation k,
    FurtherNotions.BirationalMorphism.not_isIso_normalisation k⟩

open MvPolynomial in
/-- The chart `(x, y) ↦ (x, xy)` of the blow-up of the plane at the origin is birational.  It
contracts the line `x = 0` to the origin, so it is not an isomorphism. -/
theorem isBirational_blowUpChart (k : Type u) [Field k] :
    let φ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![X 0, X 0 * X 1]
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).IsBirational ∧
      ¬ IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  intro φ
  have h0 : φ (X 0) = X 0 := aeval_X _ _
  have h1 : φ (X 1) = X 0 * X 1 := aeval_X _ _
  constructor
  · refine FurtherNotions.BirationalMorphism.isBirational_of_forall_exists φ.toRingHom ?_
      (X_ne_zero 0) fun p => ?_
    · let K := FractionRing (MvPolynomial (Fin 2) k)
      let ι : MvPolynomial (Fin 2) k →ₐ[k] K := IsScalarTower.toAlgHom k _ K
      have hι : Function.Injective ι := IsFractionRing.injective _ K
      have hx : ι (X 0) ≠ 0 := fun h => X_ne_zero 0 (hι (h.trans (map_zero ι).symm))
      have h : (aeval ![ι (X 0), ι (X 1) / ι (X 0)]).comp φ = ι := algHom_ext fun i => by
        fin_cases i
        · simp [h0]
        · simp [h1, mul_div_cancel₀ _ hx]
      refine Function.Injective.of_comp (f := aeval ![ι (X 0), ι (X 1) / ι (X 0)]) ?_
      exact (congrArg DFunLike.coe h ▸ hι :)
    · change ∃ c n, φ c = φ (X 0) ^ n * p
      simp only [h0]
      induction p using MvPolynomial.induction_on with
      | C r => exact ⟨C r, 0, by simp [φ]⟩
      | add p q hp hq =>
        obtain ⟨c, n, hc⟩ := hp
        obtain ⟨d, m, hd⟩ := hq
        exact ⟨X 0 ^ m * c + X 0 ^ n * d, n + m, by
          rw [map_add, map_mul, map_mul, map_pow, map_pow, h0, hc, hd]; ring⟩
      | mul_X p i hp =>
        obtain ⟨c, n, hc⟩ := hp
        fin_cases i
        · exact ⟨c * X 0, n, by rw [map_mul, hc, h0]; exact mul_assoc _ _ _⟩
        · exact ⟨c * X 1, n + 1, by rw [map_mul, hc, h1]; ring_nf; rfl⟩
  · intro h
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom φ.toRingHom).op) := h
    have := Spec.fullyFaithful.isIso_of_isIso_map (CommRingCat.ofHom φ.toRingHom).op
    have : IsIso (CommRingCat.ofHom φ.toRingHom) := isIso_of_op _
    obtain ⟨p, hp⟩ := (ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom φ.toRingHom)).2
      (X 1 : MvPolynomial (Fin 2) k)
    have h2 (y : k) : (aeval ![0, y]).comp φ = aeval (0 : Fin 2 → k) := algHom_ext fun i => by
      fin_cases i
      · simp [h0]
      · simp [h1]
    have h3 (y : k) : aeval (0 : Fin 2 → k) p = y := by
      rw [← h2 y]
      refine (congrArg (aeval ![0, y]) hp).trans (by simp)
    exact zero_ne_one ((h3 0).symm.trans (h3 1))

/-- An isomorphism over an open set is an isomorphism over every smaller one. -/
theorem isIso_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : U ≤ V)
    [IsIso (f ∣_ V)] : IsIso (f ∣_ U) := by
  have e : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 h]
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _)
    (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U) ≪≫ morphismRestrictEq f e)).1
      (inferInstanceAs (IsIso (f ∣_ V ∣_ _)))

/-- Where a morphism is an isomorphism, preimages of dense sets are dense. -/
theorem dense_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens} [IsIso (f ∣_ V)]
    (hV : Dense ((f ⁻¹ᵁ V : X.Opens) : Set X)) {U : Y.Opens} (hU : Dense (U : Set Y)) :
    Dense ((f ⁻¹ᵁ (V ⊓ U) : X.Opens) : Set X) := by
  have h := ((hU.preimage V.ι.isOpenEmbedding.isOpenMap).preimage
    (f ∣_ V).isOpenEmbedding.isOpenMap)
  have hr : DenseRange (f ⁻¹ᵁ V).ι := by
    rwa [DenseRange, Scheme.Opens.range_ι]
  refine (hr.dense_image (f ⁻¹ᵁ V).ι.continuous h).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · exact x.2
  · change f x.1 ∈ U
    rw [← morphismRestrict_base_coe]
    exact hx

/-- A composition of birational morphisms is birational. -/
theorem isBirational_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.IsBirational)
    (hg : g.IsBirational) : (f ≫ g).IsBirational := by
  obtain ⟨V, hV, hfV, _⟩ := hf
  obtain ⟨W, hW, hgW, _⟩ := hg
  let T : W.toScheme.Opens := inv (g ∣_ W) ⁻¹ᵁ ((g ⁻¹ᵁ W).ι ⁻¹ᵁ V)
  have hT : g ⁻¹ᵁ (W.ι ''ᵁ T) = V ⊓ g ⁻¹ᵁ W := by
    rw [← image_morphismRestrict_preimage, ← Scheme.Hom.comp_preimage, IsIso.hom_inv_id,
      Scheme.Hom.id_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm]
  refine ⟨W.ι ''ᵁ T, ?_, ?_, ?_⟩
  · have hr : DenseRange W.ι := by rwa [DenseRange, Scheme.Opens.range_ι]
    exact hr.dense_image W.ι.continuous
      ((hV.preimage (g ⁻¹ᵁ W).ι.isOpenEmbedding.isOpenMap).preimage
        (inv (g ∣_ W)).isOpenEmbedding.isOpenMap)
  · rw [Scheme.Hom.comp_preimage, hT]
    exact dense_preimage f hfV hgW
  · have h1 : W.ι ''ᵁ T ≤ W := (Set.image_subset_range _ _).trans_eq W.range_ι
    have h2 : IsIso (f ∣_ g ⁻¹ᵁ (W.ι ''ᵁ T)) := isIso_restrict_of_le f (V := V) (hT ▸ inf_le_left)
    have h3 : IsIso (g ∣_ (W.ι ''ᵁ T)) := isIso_restrict_of_le g h1
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3

/-- Add to a scheme `Y` a non-empty scheme `P` over it.  The result is an isomorphism over every
open set that `P` misses.  It is not birational, because the preimage of such an open set is not
dense. -/
theorem not_isBirational_coprodDesc {P Y : Scheme.{u}} [Nonempty P] (g : P ⟶ Y) {V : Y.Opens}
    (hV : ∀ p, g p ∉ V) :
    IsIso (coprod.desc (𝟙 Y) g ∣_ V) ∧ ¬ (coprod.desc (𝟙 Y) g).IsBirational :=
  ⟨FurtherNotions.BirationalMorphism.isIso_restrict_coprodDesc g hV,
    FurtherNotions.BirationalMorphism.not_isBirational_coprodDesc g⟩

/-- A morphism from the empty scheme to a non-empty scheme is not birational. -/
theorem not_isBirational_of_isEmpty {X Y : Scheme.{u}} [IsEmpty X] [Nonempty Y]
    (f : X ⟶ Y) : ¬ f.IsBirational := by
  rintro ⟨V, hV, -, _⟩
  obtain ⟨y, hy⟩ := hV.nonempty
  exact isEmptyElim ((f ⁻¹ᵁ V).ι (inv (f ∣_ V) ⟨y, hy⟩))

/-- A birational morphism has dense image. -/
theorem dense_range {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : f.IsBirational) :
    Dense (Set.range f) := by
  obtain ⟨V, hV, -, _⟩ := hf
  refine hV.mono fun y hy => ?_
  obtain ⟨z, rfl⟩ : y ∈ Set.range V.ι := by rwa [Scheme.Opens.range_ι]
  refine ⟨(f ⁻¹ᵁ V).ι (inv (f ∣_ V) z), ?_⟩
  rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (inv (f ∣_ V)), IsIso.inv_hom_id]
  rfl

/-- A birational morphism is the same as a partial isomorphism `e : U ≅ V` between dense opens
with `U = f⁻¹V` and `f|_U = e`. -/
theorem isBirational_iff_partialIso {X Y : Scheme.{u}} {f : X ⟶ Y} :
    f.IsBirational ↔ ∃ e : X.PartialIso Y, e.source = f ⁻¹ᵁ e.target ∧
      e.source.ι ≫ f = e.iso.hom ≫ e.target.ι := by
  refine ⟨fun ⟨V, hV, hU, _⟩ => ⟨⟨f ⁻¹ᵁ V, hU, V, hV, asIso (f ∣_ V)⟩, rfl,
    (morphismRestrict_ι f V).symm⟩, fun ⟨e, he, hf⟩ => ?_⟩
  obtain ⟨U, hU, V, hV, i⟩ := e
  obtain rfl : U = f ⁻¹ᵁ V := he
  refine ⟨V, hV, hU, ?_⟩
  have : i.hom = f ∣_ V := by
    rw [← cancel_mono V.ι, morphismRestrict_ι]; exact hf.symm
  exact this ▸ i.isIso_hom

/-- Birational source and target are birational schemes. -/
theorem birational {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : f.IsBirational) :
    Scheme.Birational X Y :=
  let ⟨e, _⟩ := isBirational_iff_partialIso.1 hf
  ⟨e⟩

/-- A birational morphism between schemes with one point is an isomorphism. -/
theorem isIso_of_isBirational_subsingleton {X Y : Scheme.{u}} [Subsingleton X] [Subsingleton Y]
    [Nonempty X] [Nonempty Y] {f : X ⟶ Y} (hf : f.IsBirational) : IsIso f := by
  obtain ⟨e, -, he⟩ := isBirational_iff_partialIso.1 hf
  have hs : e.source = ⊤ := by
    obtain ⟨x, hx⟩ := e.dense_source.nonempty
    exact TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  have ht : e.target = ⊤ := by
    obtain ⟨x, hx⟩ := e.dense_target.nonempty
    exact TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  have : IsIso e.source.ι := by rw [hs]; exact X.topIso.isIso_hom
  have : IsIso e.target.ι := by rw [ht]; exact Y.topIso.isIso_hom
  exact (isIso_comp_left_iff e.source.ι f).1 (he ▸ inferInstance)

/-- `Spec ℂ → Spec ℝ` is finite and surjective, and is not birational: its degree is two. -/
theorem not_isBirational_specComplex :
    ¬ Scheme.Hom.IsBirational (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  intro h
  have := isIso_of_isBirational_subsingleton h
  have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)).op) := this
  have := Spec.fullyFaithful.isIso_of_isIso_map (CommRingCat.ofHom (algebraMap ℝ ℂ)).op
  have : IsIso (CommRingCat.ofHom (algebraMap ℝ ℂ)) := isIso_of_op _
  have hb := ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (algebraMap ℝ ℂ))
  obtain ⟨r, hr⟩ := hb.2 Complex.I
  exact zero_ne_one (α := ℝ) (by simpa using congrArg Complex.im hr)

end AlgebraicGeometry.BirationalMorphismTests
