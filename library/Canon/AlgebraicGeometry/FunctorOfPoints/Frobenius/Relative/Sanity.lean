import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.Relative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.FractionRing

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry.Sanity.FrobeniusRelative

variable (p : ℕ) [Fact p.Prime]

/-- `Γ(Spec R, ⊤) ≅ R` composed with its inverse is the identity on elements. -/
theorem ΓSpecIso_hom_inv_apply (R : CommRingCat.{u}) (r : R) :
    (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r) = r := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id]
  rfl

/-- The inverse of `Γ(Spec R, ⊤) ≅ R` composed with it is the identity on sections. -/
theorem ΓSpecIso_inv_hom_apply (R : CommRingCat.{u}) (a : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom a) = a := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]
  rfl

/-- The affine line `𝔸¹_{𝔽_p} = Spec 𝔽_p[T]`. -/
noncomputable abbrev line : Scheme.{0} := Spec (.of (Polynomial (ZMod p)))

/-- The structure morphism `𝔸¹_{𝔽_p} ⟶ Spec 𝔽_p`. -/
noncomputable abbrev affineLine : line p ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))

/-- The absolute Frobenius of `Spec 𝔽_p` is the identity (`a ^ p = a` on `𝔽_p`). -/
theorem absoluteFrobenius_spec_zmod (h : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0) :
    (Spec (.of (ZMod p))).absoluteFrobenius p h = 𝟙 _ :=
  ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a => by
    rw [Scheme.Hom.id_appTop]
    change a ^ p = a
    rw [← ΓSpecIso_inv_hom_apply _ a, ← map_pow, ZMod.pow_card]))

/-- The absolute Frobenius of `𝔸¹_{𝔽_p}` is not the identity (`T ^ p ≠ T`). -/
theorem absoluteFrobenius_line_ne_id (h : (p : Γ(line p, ⊤)) = 0) :
    (line p).absoluteFrobenius p h ≠ 𝟙 _ := by
  intro e
  have h1 : ((line p).absoluteFrobenius p h).appTop.hom
      ((Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).inv.hom Polynomial.X) =
      (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).inv.hom (Polynomial.X ^ p) := by
    rw [map_pow]
    rfl
  rw [e, Scheme.Hom.id_appTop] at h1
  have hX' : (Polynomial.X : Polynomial (ZMod p)) = Polynomial.X ^ p :=
    (ΓSpecIso_hom_inv_apply (.of (Polynomial (ZMod p))) Polynomial.X).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of (Polynomial (ZMod p)))).hom.hom h1).trans
        (ΓSpecIso_hom_inv_apply _ _))
  have h' := congrArg Polynomial.natDegree hX'
  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at h'
  exact (Fact.out : p.Prime).one_lt.ne h'

/-- `X^(p)` with its structure morphism is the base change of `f : X ⟶ S` along `F_S`: the square
`(pr₁, X^(p).hom, f, F_S)` is cartesian.
Catalogue: ht-con-frobenius-twist. -/
theorem frobeniusTwist_isPullback {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0) :
    IsPullback (pullback.fst f (S.absoluteFrobenius p hS)) (f.frobeniusTwist p hS).hom f
      (S.absoluteFrobenius p hS) :=
  IsPullback.of_hasPullback _ _

/-- Non-instance: for `S = 𝔸¹_{𝔽_p}` over itself, the structure morphism of `S^(p)` is not the
composite `S^(p) ⟶ S ⟶ S` of the first projection with `𝟙 S`. Otherwise `F_S = 𝟙`.
Catalogue: ht-con-frobenius-twist. -/
theorem frobeniusTwist_hom_ne_fst (hS : (p : Γ(line p, ⊤)) = 0) :
    (Scheme.Hom.frobeniusTwist p (𝟙 (line p)) hS).hom ≠
      pullback.fst (𝟙 (line p)) ((line p).absoluteFrobenius p hS) ≫ 𝟙 (line p) := by
  intro e
  have hiso : IsIso (Scheme.Hom.frobeniusTwist p (𝟙 (line p)) hS).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 (line p)) ((line p).absoluteFrobenius p hS)))
  have hc := pullback.condition (f := 𝟙 (line p)) (g := (line p).absoluteFrobenius p hS)
  rw [← e] at hc
  have hc' : (Scheme.Hom.frobeniusTwist p (𝟙 (line p)) hS).hom =
      (Scheme.Hom.frobeniusTwist p (𝟙 (line p)) hS).hom ≫ (line p).absoluteFrobenius p hS := hc
  apply absoluteFrobenius_line_ne_id p hS
  rw [← cancel_epi (Scheme.Hom.frobeniusTwist p (𝟙 (line p)) hS).hom, ← hc', Category.comp_id]

/-- The defining square: `F_{X/S}` composed with the projection `X^(p) ⟶ X` is the absolute
Frobenius `F_X`, and `F_{X/S}` is a morphism over `S`.
Catalogue: ht-con-relative-frobenius. -/
theorem relativeFrobenius_fst_hom {X S : Scheme.{u}} (f : X ⟶ S) (hS : (p : Γ(S, ⊤)) = 0)
    (hX : (p : Γ(X, ⊤)) = 0) :
    f.relativeFrobenius p hS ≫ pullback.fst f (S.absoluteFrobenius p hS) =
        X.absoluteFrobenius p hX ∧
      f.relativeFrobenius p hS ≫ (f.frobeniusTwist p hS).hom = f :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- Degenerate case: the relative Frobenius of `S` over itself is an isomorphism `S ≅ S^(p)`,
although the absolute Frobenius `F_S` need not be one.
Catalogue: ht-con-relative-frobenius. -/
theorem relativeFrobenius_self_isIso {S : Scheme.{u}} (hS : (p : Γ(S, ⊤)) = 0) :
    IsIso (Scheme.Hom.relativeFrobenius p (𝟙 S) hS) := by
  have e : Scheme.Hom.relativeFrobenius p (𝟙 S) hS ≫
      (Scheme.Hom.frobeniusTwist p (𝟙 S) hS).hom = 𝟙 S :=
    pullback.lift_snd _ _ _
  have : IsIso (Scheme.Hom.frobeniusTwist p (𝟙 S) hS).hom :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 S) (S.absoluteFrobenius p hS)))
  exact IsIso.of_isIso_fac_right e

/-- Test (over a perfect base `F_{X/S}` is the absolute Frobenius): over `S = Spec 𝔽_p` the
projection `X^(p) ⟶ X` is an isomorphism, and through it `F_{X/S}` is `F_X`.
Catalogue: ht-con-relative-frobenius. -/
theorem relativeFrobenius_zmod {X : Scheme.{0}} (f : X ⟶ Spec (.of (ZMod p)))
    (hS : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) :
    IsIso (pullback.fst f ((Spec (.of (ZMod p))).absoluteFrobenius p hS)) ∧
      f.relativeFrobenius p hS ≫ pullback.fst f ((Spec (.of (ZMod p))).absoluteFrobenius p hS) =
        X.absoluteFrobenius p hX := by
  refine ⟨?_, (relativeFrobenius_fst_hom p f hS hX).1⟩
  rw [absoluteFrobenius_spec_zmod p hS]
  exact inferInstanceAs (IsIso (pullback.fst f (𝟙 _)))

/-- Non-instance: on `𝔸¹_{𝔽_p}` over `Spec 𝔽_p`, `F_{X/S}` followed by the projection (an
isomorphism there) is not the identity: `F_{X/S}` is not the identification `X ≅ X^(p)`.
Catalogue: ht-con-relative-frobenius. -/
theorem relativeFrobenius_affineLine_fst_ne_id (hS : (p : Γ(Spec (.of (ZMod p)), ⊤)) = 0) :
    (affineLine p).relativeFrobenius p hS ≫
      pullback.fst (affineLine p) ((Spec (.of (ZMod p))).absoluteFrobenius p hS) ≠ 𝟙 _ := by
  have hX : (p : Γ(line p, ⊤)) = 0 := by
    rw [← map_natCast (affineLine p).appTop.hom, hS, map_zero]
  rw [(relativeFrobenius_fst_hom p (affineLine p) hS hX).1]
  exact absoluteFrobenius_line_ne_id p hX

/-- The rational function field `𝔽_p(t)`. -/
abbrev Fpt : Type := FractionRing (Polynomial (ZMod p))

/-- In a perfect field of characteristic `p`, every Kähler differential over `𝔽_p`
vanishes, since `d(zᵖ) = p zᵖ⁻¹ dz = 0`. -/
theorem kaehler_eq_zero_of_perfect {κ : Type*} [Field κ] [Algebra (ZMod p) κ] [PerfectRing κ p]
    (m : Ω[κ⁄ZMod p]) : m = 0 := by
  have hp0 : (p : κ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) κ), ZMod.natCast_self, map_zero]
  have hD : ∀ y : κ, KaehlerDifferential.D (ZMod p) κ y = 0 := fun y => by
    obtain ⟨z, rfl⟩ := (PerfectRing.bijective_frobenius (R := κ) (p := p)).2 y
    change KaehlerDifferential.D (ZMod p) κ (z ^ p) = 0
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul κ, hp0, zero_smul]
  have hm : m ∈ Submodule.span κ (Set.range (KaehlerDifferential.D (ZMod p) κ)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hsub : Set.range (KaehlerDifferential.D (ZMod p) κ) ⊆ ({0} : Set Ω[κ⁄ZMod p]) := by
    rintro _ ⟨y, rfl⟩
    exact hD y
  have := Submodule.span_mono hsub hm
  rwa [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at this

/-- `dt ≠ 0` in `Ω[𝔽_p(t)⁄𝔽_p]`. Through `𝔽_p(t) ⊗ Ω[𝔽_p[t]⁄𝔽_p] ≅ Ω[𝔽_p(t)⁄𝔽_p]`
(a localization is formally étale) and `Ω[𝔽_p[t]⁄𝔽_p] ≅ 𝔽_p[t]`, `dt` goes to `1`. -/
theorem D_X_ne_zero :
    KaehlerDifferential.D (ZMod p) (Fpt p)
      (algebraMap (Polynomial (ZMod p)) (Fpt p) Polynomial.X) ≠ 0 := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := Fpt p)
    (nonZeroDivisors (Polynomial (ZMod p)))
  intro h
  let F : Fpt p ⊗[Polynomial (ZMod p)] Ω[Polynomial (ZMod p)⁄ZMod p] →ₗ[Polynomial (ZMod p)]
      Fpt p :=
    (TensorProduct.rid (Polynomial (ZMod p)) (Fpt p)).toLinearMap ∘ₗ
      (KaehlerDifferential.polynomialEquiv (ZMod p)).toLinearMap.lTensor (Fpt p)
  have h3 : F (1 ⊗ₜ KaehlerDifferential.D (ZMod p) (Polynomial (ZMod p)) Polynomial.X) = 1 := by
    simp [F]
  have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap (ZMod p)
    (Polynomial (ZMod p)) (Fpt p) Polynomial.X
  rw [h, map_zero] at h1
  exact zero_ne_one ((map_zero F).symm.trans ((congrArg F h1).trans h3))

/-- A perfect field of characteristic `p` has the empty family as a p-basis, since its
module of Kähler differentials vanishes.
Catalogue: ht-def-p-basis. -/
theorem isPBasis_empty_of_perfect {κ : Type*} [Field κ] [Algebra (ZMod p) κ] [PerfectRing κ p] :
    IsPBasis p (Empty.elim : Empty → κ) :=
  ⟨linearIndependent_empty_type, Submodule.eq_top_iff'.mpr fun m => by
    rw [kaehler_eq_zero_of_perfect p m]
    exact Submodule.zero_mem _⟩

/-- A perfect field of characteristic `p` has only the empty p-basis: every p-basis is
indexed by an empty type.
Catalogue: ht-def-p-basis. -/
theorem isEmpty_of_isPBasis_of_perfect {κ : Type*} [Field κ] [Algebra (ZMod p) κ]
    [PerfectRing κ p] {ι : Type*} {x : ι → κ} (hx : IsPBasis p x) : IsEmpty ι :=
  ⟨fun i => hx.1.ne_zero i (kaehler_eq_zero_of_perfect p _)⟩

/-- Non-instance: the empty family is not a p-basis of the imperfect field `𝔽_p(t)`, because
`dt ≠ 0` lies outside the span of the empty family.
Catalogue: ht-def-p-basis. -/
theorem not_isPBasis_empty_Fpt : ¬ IsPBasis p (Empty.elim : Empty → Fpt p) := by
  rintro ⟨-, hspan⟩
  apply D_X_ne_zero p
  have hm : KaehlerDifferential.D (ZMod p) (Fpt p)
      (algebraMap (Polynomial (ZMod p)) (Fpt p) Polynomial.X) ∈
      (⊤ : Submodule (Fpt p) Ω[Fpt p⁄ZMod p]) := Submodule.mem_top
  rw [← hspan, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hm
  exact hm

end AlgebraicGeometry.Sanity.FrobeniusRelative
