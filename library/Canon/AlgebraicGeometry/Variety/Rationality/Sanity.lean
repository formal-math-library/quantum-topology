import Canon.AlgebraicGeometry.Variety.Rationality
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- An empty scheme is not birational to a nonempty one, over any base. -/
theorem not_birationalOver_of_isEmpty_of_nonempty {S Y Z : Scheme.{u}} [IsEmpty Y] [Nonempty Z]
    (sY : Y ⟶ S) (sZ : Z ⟶ S) : ¬ Scheme.BirationalOver sY sZ := by
  rintro ⟨e, -⟩
  obtain ⟨z, hz⟩ := e.dense_target.nonempty
  exact isEmptyElim ((e.iso.inv ≫ e.source.ι) (⟨z, hz⟩ : e.target))

/-- Affine space over a nonempty scheme is nonempty. -/
theorem nonempty_affineSpace_of_nonempty (n : Type u) (S : Scheme.{u}) [Nonempty S] :
    Nonempty 𝔸(n; S) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨x, -⟩ := (𝔸(n; S) ↘ S).surjective s
  exact ⟨x⟩

/-- `Spec k` is nonempty. -/
theorem nonempty_spec_field : Nonempty (Spec (.of k)) :=
  inferInstanceAs (Nonempty (PrimeSpectrum k))

/-- `𝔸⁰_X ⟶ X` is an isomorphism: `Spec ℤ[∅]` is terminal. -/
theorem isIso_affineSpace_fin_zero_over (X : Scheme.{u}) :
    IsIso (𝔸(ULift.{u} (Fin 0); X) ↘ X) := by
  have hT : IsTerminal (Spec (.of (MvPolynomial (ULift.{u} (Fin 0)) (ULift.{u} ℤ)))) :=
    specULiftZIsTerminal.ofIso (Scheme.Spec.mapIso (MvPolynomial.isEmptyAlgEquiv (ULift.{u} ℤ)
      (ULift.{u} (Fin 0))).toRingEquiv.toCommRingCatIso.op)
  have : IsIso (terminal.from (Spec (.of (MvPolynomial (ULift.{u} (Fin 0)) (ULift.{u} ℤ))))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  show IsIso (pullback.fst _ _)
  infer_instance

/-- For a field `R`, the germ `R → k(Spec R)` at the generic point is bijective. -/
theorem bijective_germ_functionField_spec (R : CommRingCat.{u}) [IsDomain R] (hR : IsField R) :
    Function.Bijective ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial).hom := by
  have h : ((Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial).hom =
      algebraMap R (Spec R).functionField := by
    rfl
  rw [h]
  exact ⟨IsFractionRing.injective R _, IsFractionRing.surjective_iff_isField.mpr hR⟩

/-- `𝔸ⁿ_k` is integral. -/
theorem isIntegral_affineSpace_spec_field (n : ℕ) :
    IsIntegral 𝔸(ULift.{u} (Fin n); Spec (.of k)) := by
  have := nonempty_spec_field (k := k)
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin n)) (Spec (.of k))
  exact isIntegral_of_isOpenImmersion (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).hom

/-- The one-point space `Spec k` has Krull dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]

/-- No dimension `d : WithBot ℕ∞` has `d + 1 = 0`. -/
theorem withBot_enat_add_one_ne_zero (d : WithBot ℕ∞) : d + 1 ≠ 0 := by
  induction d using WithBot.recBotCoe with
  | bot => simp only [WithBot.bot_add, ne_eq, WithBot.bot_ne_zero, not_false_eq_true]
  | coe m =>
    intro h
    have h' : m + 1 = 0 := by exact_mod_cast h
    exact one_ne_zero (add_eq_zero.mp h').2

/-- The affine line `𝔸¹_k` has Krull dimension `1`: it is `Spec k[t]` and `dim k[t] = dim k + 1`. -/
theorem topologicalKrullDim_affineLine :
    topologicalKrullDim 𝔸(ULift.{u} (Fin 1); Spec (.of k)) = 1 := by
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k))).isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) k)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
  simp only [Nat.card_unique, Nat.cast_one, zero_add]

/-- Affine `n`-space `𝔸ⁿ_k` is rational over `k` (Mathlib instance; the `𝔸ⁿ` form of
⸢`ℙⁿ` is rational⸣). -/
theorem isRationalOver_affineSpace (n : ℕ) :
    Scheme.IsRationalOver (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) :=
  inferInstance

section ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k) in
/-- Projective `n`-space `ℙⁿ_k = Proj k[x₀, …, xₙ]` (graded by total degree) over `Spec k`, through
`Spec` of the degree-zero part `k → k[x₀, …, xₙ]₀`. -/
noncomputable def projectiveSpaceToSpec (n : ℕ) :
    Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) k) ⟶ Spec (.of k) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    (algebraMap k (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) k 0)))

variable (k) in
/-- Test (stated, not proved): `ℙⁿ_k` is rational over `k` for every `n`. The proof needs the
chart `D₊(x₀) ≅ 𝔸ⁿ_k` (the degree-zero part of `k[x₀, …, xₙ][x₀⁻¹]` is `k[x₁/x₀, …, xₙ/x₀]`) and
the density of `D₊(x₀)` in `Proj`, neither of which Mathlib's `Proj` API provides. -/
def IsRationalOverProjectiveSpace : Prop :=
  ∀ n : ℕ, Scheme.IsRationalOver (projectiveSpaceToSpec k n)

end ProjectiveSpace

/-- Degenerate case: the empty `k`-scheme is not rational over `k` (`𝔸ⁿ_k` is nonempty). -/
theorem not_isRationalOver_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ Scheme.IsRationalOver f := by
  intro h
  obtain ⟨n, hn⟩ := h.1
  have := nonempty_spec_field (k := k)
  have := nonempty_affineSpace_of_nonempty n (Spec (.of k))
  exact not_birationalOver_of_isEmpty_of_nonempty _ _ hn

/-- A rational scheme is stably rational (take `m = 0`: `𝔸⁰_X = X`). -/
theorem isStablyRationalOver_of_isRationalOver {S : Scheme.{u}} (sX : X ⟶ S)
    [Scheme.IsRationalOver sX] : Scheme.IsStablyRationalOver sX := by
  have := isIso_affineSpace_fin_zero_over X
  exact ⟨0, Scheme.BirationalOver.isRationalOver _ sX
    (Scheme.Hom.birationalOver (𝔸(ULift.{u} (Fin 0); X) ↘ X) sX _ rfl)⟩

/-- Degenerate case: the empty scheme is not stably rational over a nonempty base (`𝔸ᵐ_∅` is
empty, `𝔸ⁿ_S` is not). -/
theorem not_isStablyRationalOver_of_isEmpty {S : Scheme.{u}} [IsEmpty X] [Nonempty S]
    (sX : X ⟶ S) : ¬ Scheme.IsStablyRationalOver sX := by
  rintro ⟨m, h⟩
  obtain ⟨n, hn⟩ := h.1
  have : IsEmpty 𝔸(ULift.{u} (Fin m); X) :=
    ⟨fun p ↦ isEmptyElim ((𝔸(ULift.{u} (Fin m); X) ↘ X) p)⟩
  have := nonempty_affineSpace_of_nonempty n S
  exact not_birationalOver_of_isEmpty_of_nonempty _ _ hn

/-- The identity of an integral scheme is separably dominant (`k(X) = k(X)`, degree one). -/
theorem isSeparablyDominant_id_toRationalMap [IsIntegral X] :
    (Scheme.Hom.toRationalMap (𝟙 X)).IsSeparablyDominant := by
  refine ⟨inferInstance, 𝟙 _, ?_, RingHom.Finite.id _, Algebra.isSeparable_self _⟩
  simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap,
    Category.comp_id, Spec.map_id, Category.id_comp]

/-- Non-instance: `Spec k(t) ⟶ Spec k` is dominant but not separably dominant, since `k(t)` is not
finite over `k`. -/
theorem not_isSeparablyDominant_spec_ratFunc :
    ¬ Scheme.RationalMap.IsSeparablyDominant
      (Spec.map (CommRingCat.ofHom (algebraMap k (RatFunc k)))).toRationalMap := by
  rintro ⟨-, ι, hι, hfin, -⟩
  let := ι.hom.toAlgebra
  have := hfin
  simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap,
    Spec.fromSpecStalk_eq, ← Spec.map_comp, Spec.map_inj] at hι
  let eK := RingEquiv.ofBijective _ (bijective_germ_functionField_spec (.of k) (Field.toIsField k))
  let eL := RingEquiv.ofBijective _
    (bijective_germ_functionField_spec (.of (RatFunc k)) (Field.toIsField (RatFunc k)))
  have : Module.Finite k (RatFunc k) := by
    refine Module.Finite.of_equiv_equiv eK.symm eL.symm (RingHom.ext fun x ↦ ?_)
    obtain ⟨a, rfl⟩ := eK.surjective x
    have ha := congrArg (fun φ ↦ φ.hom a) hι
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      CommRingCat.hom_ofHom] at ha
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      RingEquiv.symm_apply_apply, RingEquiv.eq_symm_apply]
    exact ha.trans rfl
  exact RatFunc.transcendental_X (K := k) (Algebra.IsIntegral.isIntegral _).isAlgebraic

/-- Affine `n`-space `𝔸ⁿ_k` is separably unirational over `k`, for every `n` including `n = 0`,
through the identity. -/
theorem isSeparablyUnirational_affineSpace (n : ℕ) :
    IsSeparablyUnirational (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := by
  have := isIntegral_affineSpace_spec_field (k := k) n
  exact ⟨this, n, Scheme.Hom.toRationalMap (𝟙 𝔸(ULift.{u} (Fin n); Spec (.of k))),
    isSeparablyDominant_id_toRationalMap (X := 𝔸(ULift.{u} (Fin n); Spec (.of k))),
    (inferInstance : (Scheme.Hom.toRationalMap (𝟙 𝔸(ULift.{u} (Fin n); Spec (.of k)))).IsOver
      (Spec (.of k)))⟩

/-- Degenerate case: the empty `k`-scheme is not separably unirational. -/
theorem not_isSeparablyUnirational_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsSeparablyUnirational f := by
  rintro ⟨hX, -⟩
  exact not_nonempty_iff.mpr ‹IsEmpty X› hX.nonempty

/-- The affine line `𝔸¹_k` is ruled, with `Y = Spec k`. -/
theorem isRuled_affineLine :
    IsRuled (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  refine ⟨Spec (.of k), 𝟙 _, inferInstance, by constructor, inferInstance, ?_⟩
  rw [Category.comp_id]
  exact Scheme.BirationalOver.refl _

/-- Degenerate case: the empty `k`-scheme is not ruled (`Y` integral makes `Y × 𝔸¹` nonempty). -/
theorem not_isRuled_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) : ¬ IsRuled f := by
  rintro ⟨Y, g, hY, -, -, h⟩
  have := hY.nonempty
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) Y
  exact not_birationalOver_of_isEmpty_of_nonempty _ _ h

/-- The affine line `𝔸¹_k` is uniruled, with `Y = Spec k` and the identity `𝔸¹_k ⇢ 𝔸¹_k`
(`dim Spec k + 1 = 0 + 1 = dim 𝔸¹_k`). -/
theorem isUniruled_affineLine :
    IsUniruled (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  refine ⟨Spec (.of k), 𝟙 _, inferInstance, by constructor, inferInstance, ?_, ?_⟩
  · rw [topologicalKrullDim_affineLine, topologicalKrullDim_spec_field, zero_add]
  · rw [Category.comp_id]
    exact ⟨Scheme.Hom.toRationalMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k))), inferInstance,
      inferInstance⟩

/-- Poonen's convention: the point `Spec k` is not uniruled (no `Y` has `dim Y + 1 = 0`). -/
theorem not_isUniruled_spec_field : ¬ IsUniruled (𝟙 (Spec (.of k))) := by
  rintro ⟨Y, g, -, -, -, hdim, -⟩
  rw [topologicalKrullDim_spec_field] at hdim
  exact withBot_enat_add_one_ne_zero _ hdim

/-- Degenerate case: the empty `k`-scheme is not uniruled (no rational map from the nonempty
`Y × 𝔸¹` to it). -/
theorem not_isUniruled_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) : ¬ IsUniruled f := by
  rintro ⟨Y, g, hY, -, -, -, φ, -, -⟩
  have := hY.nonempty
  have := nonempty_affineSpace_of_nonempty (ULift.{u} (Fin 1)) Y
  obtain ⟨ψ, -⟩ := φ.exists_rep
  obtain ⟨x, hx⟩ := ψ.dense_domain.nonempty
  exact isEmptyElim (ψ.hom (⟨x, hx⟩ : ψ.domain))

/-- The affine line `𝔸¹_k` is separably uniruled, with `Y = Spec k` and the identity
`𝔸¹_k ⇢ 𝔸¹_k` (separably dominant of degree one). -/
theorem isSeparablyUniruled_affineLine :
    IsSeparablyUniruled (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  have := isIntegral_affineSpace_spec_field (k := k) 1
  refine ⟨this, Spec (.of k), 𝟙 _, inferInstance, by constructor, inferInstance, ?_, ?_⟩
  · rw [topologicalKrullDim_affineLine, topologicalKrullDim_spec_field, zero_add]
  · rw [Category.comp_id]
    exact ⟨Scheme.Hom.toRationalMap (𝟙 𝔸(ULift.{u} (Fin 1); Spec (.of k))),
      isSeparablyDominant_id_toRationalMap, inferInstance⟩

/-- The point `Spec k` is not separably uniruled. -/
theorem not_isSeparablyUniruled_spec_field : ¬ IsSeparablyUniruled (𝟙 (Spec (.of k))) := by
  rintro ⟨-, Y, g, -, -, -, hdim, -⟩
  rw [topologicalKrullDim_spec_field] at hdim
  exact withBot_enat_add_one_ne_zero _ hdim

/-- A separably uniruled `k`-scheme is uniruled. -/
theorem isUniruled_of_isSeparablyUniruled (f : X ⟶ Spec (.of k)) (h : IsSeparablyUniruled f) :
    IsUniruled f := by
  obtain ⟨hX, Y, g, hY, h₁, h₂, hdim, φ, hsep, hover⟩ := h
  exact ⟨Y, g, hY, h₁, h₂, hdim, φ, hsep.1, hover⟩

/-- The base change is to an algebraically closed field: "the base field is algebraically closed"
holds geometrically for every `k`-scheme. -/
theorem isGeometrically_isAlgClosed (f : X ⟶ Spec (.of k)) :
    IsGeometrically (fun {K : Type u} [Field K] {_ : Scheme.{u}} (_ : _ ⟶ Spec (.of K)) ↦
      IsAlgClosed K) f :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure k))

/-- `𝔸ⁿ_k` is (geometrically) rational: its base change is `𝔸ⁿ_{kᵃˡ}`. -/
theorem isGeometrically_isRationalOver_affineSpace (n : ℕ) :
    IsGeometrically (fun s ↦ Scheme.IsRationalOver s)
      (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := by
  have h := AffineSpace.isPullback_map (n := ULift.{u} (Fin n))
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  have hb := Scheme.Hom.birationalOver (h.isoPullback.hom :
      𝔸(ULift.{u} (Fin n); Spec (.of (AlgebraicClosure k))) ⟶
        Scheme.geometricBaseChange (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)))
    (Scheme.geometricBaseChange (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) ↘
      Spec (.of (AlgebraicClosure k))) _ h.isoPullback_hom_snd
  exact Scheme.BirationalOver.isRationalOver _ _ hb.symm

/-- Degenerate case: the empty `k`-scheme is not (geometrically) rational. -/
theorem not_isGeometrically_isRationalOver_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsGeometrically (fun s ↦ Scheme.IsRationalOver s) f := by
  have : IsEmpty (Scheme.geometricBaseChange f) :=
    ⟨fun p ↦ isEmptyElim ((pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) p)⟩
  exact not_isRationalOver_of_isEmpty _

end AlgebraicGeometry
