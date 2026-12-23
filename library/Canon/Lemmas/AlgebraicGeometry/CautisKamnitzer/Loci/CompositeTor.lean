/-
Tor independence of composed incidence loci.
-/
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.TwoBaseChanges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeIdeal
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Tor independence of composed incidence loci

Let ideals cut out loci on `R ⊗ P` and on `P ⊗ Q`, the second being a localisation of the zeros of
one regular element of `P`, regular also on the ring of the first.  Then on `P ⊗ (R ⊗ Q)` the rings
of the two pulled back loci are Tor-independent.

## Main results

* `CautisKamnitzer.secondPairHom_flat`
* `CautisKamnitzer.IsAwayPiece.exists_localization_quotient`
* `CautisKamnitzer.exists_resolution_exactAt_tensorRight`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CautisKamnitzer

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q]

/-- The triple product is flat over the last two factors. -/
theorem secondPairHom_flat : (secondPairHom R P Q).toRingHom.Flat := by
  let e : (P ⊗[ℂ] Q) ⊗[ℂ] R ≃ₐ[ℂ] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ P Q R).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm ℂ Q R))
  have h : (secondPairHom R P Q).toRingHom = e.toAlgHom.toRingHom.comp
      (algebraMap (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⊗[ℂ] R)) := by
    refine congrArg AlgHom.toRingHom (show secondPairHom R P Q =
      e.toAlgHom.comp Algebra.TensorProduct.includeLeft from ?_)
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_) <;>
      simp [e, secondPairHom, Algebra.TensorProduct.one_def]
  rw [h]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp (RingHom.Flat.of_bijective e.bijective)

/-- An algebra with the universal property of the pushout is extended from the second map. -/
theorem nonempty_restrictScalars_iso_of_pushout {A B C : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C] (i : P →ₐ[ℂ] A) (χ : P →ₐ[ℂ] B)
    (a : A →ₐ[ℂ] C) (b : B →ₐ[ℂ] C) (h : a.comp i = b.comp χ)
    (huniv : ∀ (D : Type) [CommRing D] [Algebra ℂ D] (a' : A →ₐ[ℂ] D) (b' : B →ₐ[ℂ] D),
      a'.comp i = b'.comp χ → ∃ ψ : C →ₐ[ℂ] D, ψ.comp a = a' ∧ ψ.comp b = b')
    (hext : ∀ θ : C →ₐ[ℂ] C, θ.comp a = a → θ.comp b = b → θ = AlgHom.id ℂ C) :
    letI := χ.toRingHom.toAlgebra
    Nonempty ((ModuleCat.restrictScalars a.toRingHom).obj (ModuleCat.of C C) ≅
      (ModuleCat.extendScalars i.toRingHom).obj (ModuleCat.of P B)) := by
  let := χ.toRingHom.toAlgebra
  let := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  have : IsScalarTower ℂ P B := IsScalarTower.of_algebraMap_eq fun c => (χ.commutes c).symm
  let := (a.comp i).toRingHom.toAlgebra
  have : IsScalarTower ℂ P C :=
    IsScalarTower.of_algebraMap_eq fun c => ((a.comp i).commutes c).symm
  let a' : A →ₐ[P] C := { a.toRingHom with commutes' := fun _ => rfl }
  let b' : B →ₐ[P] C :=
    { b.toRingHom with commutes' := fun p => (DFunLike.congr_fun h p).symm }
  let φ : A ⊗[P] B →ₐ[P] C := Algebra.TensorProduct.lift a' b' fun _ _ => Commute.all _ _
  let inl : A →ₐ[ℂ] A ⊗[P] B := Algebra.TensorProduct.includeLeft
  let inr : B →ₐ[ℂ] A ⊗[P] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[P] A ⊗[P] B).restrictScalars ℂ
  obtain ⟨ψ, hψa, hψb⟩ := huniv (A ⊗[P] B) inl inr (AlgHom.ext fun p =>
    ((Algebra.TensorProduct.includeRight : B →ₐ[P] A ⊗[P] B).commutes p).symm)
  have hφa (x : A) : φ (inl x) = a x := by simp [φ, inl, a']
  have hφb (y : B) : φ (inr y) = b y := by simp [φ, inr, b']
  have h₁ : ∀ z, ψ (φ z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      rw [show x ⊗ₜ[P] y = inl x * inr y by simp [inl, inr], map_mul, map_mul, hφa, hφb,
        show ψ (a x) = inl x from DFunLike.congr_fun hψa x,
        show ψ (b y) = inr y from DFunLike.congr_fun hψb y]
  have h₂ : (φ.restrictScalars ℂ).comp ψ = AlgHom.id ℂ C := hext _
    (AlgHom.ext fun x => (congrArg φ (DFunLike.congr_fun hψa x)).trans (hφa x))
    (AlgHom.ext fun y => (congrArg φ (DFunLike.congr_fun hψb y)).trans (hφb y))
  refine ⟨(show ((ModuleCat.restrictScalars a.toRingHom).obj (ModuleCat.of C C) : ModuleCat A) ≃ₗ[A]
    ((ModuleCat.extendScalars i.toRingHom).obj (ModuleCat.of P B) : ModuleCat A) from
      ?_).toModuleIso⟩
  exact
    { toFun := fun z => ψ z
      invFun := fun z => φ z
      map_add' := fun x y => map_add ψ x y
      map_smul' := fun x z => by
        show ψ (a x * (show C from z)) = x • ψ (show C from z)
        rw [map_mul, show ψ (a x) = inl x from DFunLike.congr_fun hψa x]
        exact (Algebra.smul_def x (ψ (show C from z))).symm
      left_inv := fun z => DFunLike.congr_fun h₂ z
      right_inv := h₁ }

/-- The first pulled back locus is extended from its ring along the middle functions. -/
theorem nonempty_restrictScalars_quotient_iso (I : Ideal (R ⊗[ℂ] P)) :
    letI := ((Ideal.Quotient.mk I).comp
      (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom).toAlgebra
    Nonempty ((ModuleCat.restrictScalars (secondPairHom R P Q).toRingHom).obj
        (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I.map (firstPairHom R P Q).toRingHom)) ≅
      (ModuleCat.extendScalars (Algebra.TensorProduct.includeLeft :
        P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom).obj (ModuleCat.of P ((R ⊗[ℂ] P) ⧸ I))) := by
  let J := I.map (firstPairHom R P Q).toRingHom
  let π : R ⊗[ℂ] P →ₐ[ℂ] (R ⊗[ℂ] P) ⧸ I := IsScalarTower.toAlgHom ℂ _ _
  let a := (quotientHom J).comp (secondPairHom R P Q)
  let b₀ := (quotientHom J).comp (firstPairHom R P Q)
  let b : ((R ⊗[ℂ] P) ⧸ I) →ₐ[ℂ] (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J :=
    Ideal.Quotient.liftₐ I b₀ fun r hr =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)
  refine nonempty_restrictScalars_iso_of_pushout (A := P ⊗[ℂ] Q) (B := (R ⊗[ℂ] P) ⧸ I)
    (C := (P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ J) Algebra.TensorProduct.includeLeft
    (π.comp Algebra.TensorProduct.includeRight) a b
    (AlgHom.ext fun p => congrArg (quotientHom J) (by simp [secondPairHom, firstPairHom]))
    (fun D _ _ a' b' h => ?_) fun θ ha hb => ?_
  · let ψ : P ⊗[ℂ] (R ⊗[ℂ] Q) →ₐ[ℂ] D :=
      Algebra.TensorProduct.productMap (a'.comp Algebra.TensorProduct.includeLeft)
        (Algebra.TensorProduct.productMap ((b'.comp π).comp Algebra.TensorProduct.includeLeft)
          (a'.comp Algebra.TensorProduct.includeRight))
    have h₁ : ψ.comp (firstPairHom R P Q) = b'.comp π := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
      · simp [ψ, firstPairHom, ← Algebra.TensorProduct.one_def]
      · simpa [ψ, firstPairHom, ← Algebra.TensorProduct.one_def] using DFunLike.congr_fun h x
    have h₂ : ψ.comp (secondPairHom R P Q) = a' := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_) <;>
        simp [ψ, secondPairHom, ← Algebra.TensorProduct.one_def]
    refine ⟨Ideal.Quotient.liftₐ J ψ fun x hx => RingHom.mem_ker.1 <| (Ideal.map_le_iff_le_comap
      (K := RingHom.ker ψ.toRingHom)).2 (fun r hr => (DFunLike.congr_fun h₁ r).trans
        ((congrArg b' (Ideal.Quotient.eq_zero_iff_mem.2 hr)).trans (map_zero b'))) hx,
      AlgHom.ext fun x => DFunLike.congr_fun h₂ x, AlgHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun h₁ x
  · refine AlgHom.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine DFunLike.congr_fun (f := θ.comp (quotientHom J)) (g := quotientHom J) ?_ x
    refine Algebra.TensorProduct.ext ?_ (Algebra.TensorProduct.ext ?_ ?_)
    · refine AlgHom.ext fun p => ?_
      simpa [a, secondPairHom, Algebra.TensorProduct.one_def] using
        DFunLike.congr_fun ha (p ⊗ₜ 1)
    · refine AlgHom.ext fun r => ?_
      have e : firstPairHom R P Q (r ⊗ₜ 1) = 1 ⊗ₜ (r ⊗ₜ 1) := by
        simp [firstPairHom, ← Algebra.TensorProduct.one_def]
      show θ (quotientHom J (1 ⊗ₜ (r ⊗ₜ 1))) = quotientHom J (1 ⊗ₜ (r ⊗ₜ 1))
      rw [← e]
      exact DFunLike.congr_fun hb (π (r ⊗ₜ 1))
    · refine AlgHom.ext fun q => ?_
      simpa [a, secondPairHom, Algebra.TensorProduct.one_def] using
        DFunLike.congr_fun ha (1 ⊗ₜ q)

omit [Algebra ℂ P] in
/-- **A piece of the zeros of an element** is a localisation modulo the multiples of it. -/
theorem IsAwayPiece.exists_localization_quotient {B : Type} [CommRing B] {q : P →+* B} {e h : P}
    {J : Ideal B} (hp : IsAwayPiece q (Ideal.span {e}) h J) :
    ∃ j : Localization.Away h →+* B ⧸ J, Function.Surjective j ∧
      (∀ p, j (algebraMap P (Localization.Away h) p) = Ideal.Quotient.mk J (q p)) ∧
      ∀ t, j t = 0 ↔ ∃ t', e • t' = t := by
  obtain ⟨hin, hunit, hsurj, hker⟩ := hp
  let T := Localization.Away h
  let j : T →+* B ⧸ J := IsLocalization.Away.lift h (g := (Ideal.Quotient.mk J).comp q) hunit
  have hj (p : P) : j (algebraMap P T p) = Ideal.Quotient.mk J (q p) :=
    IsLocalization.Away.lift_eq h hunit p
  refine ⟨j, fun y => ?_, hj, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨m, r, hr⟩ := hsurj x
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit h m (S := T)
    refine ⟨(↑u⁻¹ : T) * algebraMap P T r, ?_⟩
    have hr' : j (algebraMap P T r) = j (algebraMap P T (h ^ m)) * Ideal.Quotient.mk J x := by
      rw [hj, hj, ← map_mul]
      exact (Ideal.Quotient.eq.2 hr).symm
    rw [map_mul, hr', ← mul_assoc, ← map_mul, map_pow, ← hu, Units.inv_mul, map_one, one_mul]
  · obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj h t
    have h0 := congrArg j hp
    rw [map_mul, ht, zero_mul, hj, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at h0
    obtain ⟨k, hk⟩ := hker p h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hk
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit h (m + k) (S := T)
    refine ⟨(↑u⁻¹ : T) * algebraMap P T c, ?_⟩
    have key : algebraMap P T (e * c) = ↑u * t := by
      rw [mul_comm e c, hc, map_mul, ← hp, hu, map_pow, pow_add]
      ring
    rw [Algebra.smul_def, mul_left_comm, ← map_mul, key, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨t', rfl⟩
    rw [Algebra.smul_def, map_mul, hj,
      Ideal.Quotient.eq_zero_iff_mem.2 (hin e (Ideal.mem_span_singleton_self e)), zero_mul]

/-- **Tor independence**: the second locus is a localisation of the zeros of a regular element
which is regular on the first. -/
theorem exists_resolution_exactAt_tensorRight {I₁ : Ideal (R ⊗[ℂ] P)} {I₂ : Ideal (P ⊗[ℂ] Q)}
    {e h : P} (he : IsSMulRegular P e)
    (he₁ : IsSMulRegular ((R ⊗[ℂ] P) ⧸ I₁)
      (Ideal.Quotient.mk I₁ ((1 : R) ⊗ₜ[ℂ] e)))
    (h₂ : IsAwayPiece (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
      (Ideal.span {e}) h I₂) :
    ∃ (F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ) (_ : F.IsStrictlyLE 0)
      (_ : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
      (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom))),
      QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
        (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
          ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F).ExactAt n := by
  let M := ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
    ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom)
  let F := projectiveResolution M
  let π : F.cochainComplex ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M := F.π'
  have hπ : QuasiIso π := inferInstanceAs (QuasiIso F.π')
  refine ⟨F.cochainComplex, inferInstance, CochainComplex.flat_cochainComplex F, π, hπ,
    fun n hn => ?_⟩
  let χ := (Ideal.Quotient.mk I₁).comp
    (Algebra.TensorProduct.includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom
  let : Algebra P ((R ⊗[ℂ] P) ⧸ I₁) := χ.toAlgebra
  obtain ⟨eM⟩ := nonempty_restrictScalars_quotient_iso (Q := Q) I₁
  let i : P →+* P ⊗[ℂ] Q :=
    (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
  have hi : i.Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  let N₀ := ModuleCat.of (P ⊗[ℂ] Q) ((P ⊗[ℂ] Q) ⧸ I₂)
  let := (secondPairHom R P Q).toRingHom.toAlgebra
  let eN : (ModuleCat.extendScalars (secondPairHom R P Q).toRingHom).obj N₀ ≅
      ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom) :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (P ⊗[ℂ] (R ⊗[ℂ] Q))
      I₂).toLinearEquiv.symm).toModuleIso
  refine (CochainComplex.exactAt_tensorRight_of_baseChanges secondPairHom_flat hi eM
    (CochainComplex.flat_cochainComplex F) π (N₀ := N₀) fun G hG₀ hG ρ hρ => ?_).of_iso
      ((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso eN) _).app _)
  -- the functions of the second locus are the zeros of `e` with `h` inverted
  obtain ⟨j, hjs, hj, hjk⟩ := h₂.exists_localization_quotient
  let T := Localization.Away h
  let g : ModuleCat.of P T ⟶ (ModuleCat.restrictScalars i).obj N₀ := ModuleCat.ofHom
    (Y := ((ModuleCat.restrictScalars i).obj N₀ : ModuleCat P))
    { toFun := fun t => j t
      map_add' := map_add j
      map_smul' := fun p t => by
        rw [Algebra.smul_def, map_mul, hj]
        exact (Algebra.smul_def (i p) (j t)).symm }
  have heT : IsSMulRegular T e := (TensorProduct.rid P T).isSMulRegular_congr e |>.1 (he.lTensor T)
  have heB : IsSMulRegular ((R ⊗[ℂ] P) ⧸ I₁) e := fun x y hxy => he₁ hxy
  exact CochainComplex.exactAt_tensorRight_of_regular g hjs hjk heT (heB.lTensor T) hG ρ hn

end CautisKamnitzer

end
