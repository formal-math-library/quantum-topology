/-
Two loci in the zeros of one element of the middle factor.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CompositeTor
import Canon.Lemmas.Algebra.Homology.ResolutionTensor.TwoTerm
import Canon.Lemmas.RingTheory.ExcessPushout

/-!
# Two loci in the zeros of one element of the middle factor

Let ideals cut out loci on `R ⊗ P` and on `P ⊗ Q`, both in the zeros of a regular element `e` of
`P`, the second being a localisation of these zeros.  On `P ⊗ (R ⊗ Q)` the pulled back loci meet
with one excess dimension: their ideals meet in `e` modulo the product, `e` is regular modulo the
sum, and there is no Tor beyond the first.

## Main results

* `CautisKamnitzer.IsAwayPiece.flat_quotient`, `CautisKamnitzer.flat_includeRight`
* `CautisKamnitzer.excess_tripleIdeal`
* `CautisKamnitzer.exactAt_tensorRight_triple`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CautisKamnitzer

/-- A piece is flat over the quotient it is a piece of. -/
theorem IsAwayPiece.flat_quotient {A B : Type} [CommRing A] [CommRing B] {q : A →+* B} {I : Ideal A}
    {g : A} {J : Ideal B} (hp : IsAwayPiece q I g J) :
    (Ideal.quotientMap J q (fun r hr => hp.1 r hr : I ≤ J.comap q)).Flat := by
  let f := Ideal.quotientMap J q (fun r hr => hp.1 r hr : I ≤ J.comap q)
  obtain ⟨hin, hunit, hsurj, hker⟩ := hp
  let := f.toAlgebra
  have hf (r : A) : algebraMap (A ⧸ I) (B ⧸ J) (Ideal.Quotient.mk I r) =
      Ideal.Quotient.mk J (q r) := rfl
  have : IsLocalization.Away (Ideal.Quotient.mk I g) (B ⧸ J) := by
    refine IsLocalization.Away.mk _ hunit (fun y => ?_) fun a b hab => ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨m, r, hr⟩ := hsurj x
      refine ⟨m, Ideal.Quotient.mk I r, ?_⟩
      rw [hf, hf, ← map_pow, ← map_mul, ← map_pow, mul_comm]
      exact Ideal.Quotient.eq.2 hr
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [hf, hf, Ideal.Quotient.eq, ← map_sub] at hab
      obtain ⟨m, hm⟩ := hker _ hab
      refine ⟨m, ?_⟩
      rw [← map_pow, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
      exact hm
  exact IsLocalization.flat (B ⧸ J) (Submonoid.powers (Ideal.Quotient.mk I g))

variable {R P Q : Type} [CommRing R] [Algebra ℂ R] [CommRing P] [Algebra ℂ P] [CommRing Q]
  [Algebra ℂ Q] {I₁ : Ideal (R ⊗[ℂ] P)} {I₂ : Ideal (P ⊗[ℂ] Q)} {e h : P}

variable (R P) in
open Algebra.TensorProduct in
/-- A product of two factors is flat over the second. -/
theorem flat_includeRight : (includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom.Flat := by
  let c := Algebra.TensorProduct.comm ℂ P R
  rw [show (includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom =
      c.toAlgHom.toRingHom.comp (algebraMap P (P ⊗[ℂ] R)) from
    RingHom.ext fun p => (comm_tmul ℂ p (1 : R)).symm]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp
    (RingHom.Flat.of_bijective (f := c.toAlgHom.toRingHom) c.bijective)

open Algebra.TensorProduct in
/-- **The two ideals meet in `e` modulo their product, and `e` is regular modulo their sum.** -/
theorem excess_tripleIdeal (he : IsSMulRegular P e) (he₁ : (1 : R) ⊗ₜ[ℂ] e ∈ I₁)
    (h₂ : IsAwayPiece (includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom (Ideal.span {e}) h I₂) :
    I₁.map (firstPairHom R P Q).toRingHom ⊓ I₂.map (secondPairHom R P Q).toRingHom ≤
        Ideal.span {e ⊗ₜ[ℂ] (1 : R ⊗[ℂ] Q)} ⊔
          I₁.map (firstPairHom R P Q).toRingHom * I₂.map (secondPairHom R P Q).toRingHom ∧
      ∀ a : P ⊗[ℂ] (R ⊗[ℂ] Q), e ⊗ₜ[ℂ] 1 * a ∈
          I₁.map (firstPairHom R P Q).toRingHom * I₂.map (secondPairHom R P Q).toRingHom →
        a ∈ tripleIdeal I₁ I₂ := by
  let : Algebra P (R ⊗[ℂ] P) := (includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).toRingHom.toAlgebra
  have : IsScalarTower ℂ P (R ⊗[ℂ] P) :=
    IsScalarTower.of_algebraMap_eq fun c => ((includeRight : P →ₐ[ℂ] R ⊗[ℂ] P).commutes c).symm
  let f : R ⊗[ℂ] P →ₐ[P] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
    { (firstPairHom R P Q).toRingHom with
      commutes' := fun p => by
        show firstPairHom R P Q ((1 : R) ⊗ₜ p) = p ⊗ₜ 1
        simp [firstPairHom, ← one_def] }
  let g : P ⊗[ℂ] Q →ₐ[P] P ⊗[ℂ] (R ⊗[ℂ] Q) :=
    { (secondPairHom R P Q).toRingHom with
      commutes' := fun p => by
        show secondPairHom R P Q (p ⊗ₜ (1 : Q)) = p ⊗ₜ 1
        simp [secondPairHom, ← one_def] }
  have hfg : Function.Bijective (productMap f g) :=
    bijective_productMap_middle (fun _ => rfl) f g
      (fun r => by
        show firstPairHom R P Q (r ⊗ₜ 1) = _
        simp [firstPairHom, ← one_def])
      (fun s => by
        show secondPairHom R P Q (1 ⊗ₜ s) = _
        simp [secondPairHom, ← one_def])
  have hgf : Function.Bijective (productMap g f) := AlgHom.bijective_productMap_swap hfg
  let F := Ideal.quotientMap I₂ (includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
    (fun r hr => h₂.1 r hr : Ideal.span {e} ≤ _)
  have htor : Module.IsTorsionBySet P ((P ⊗[ℂ] Q) ⧸ I₂.restrictScalars P)
      (Ideal.span {e} : Set P) := fun x a => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show (a : P) • y ∈ I₂
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (h₂.1 a a.2)
  let := htor.module
  have : IsScalarTower P (P ⧸ Ideal.span {e}) ((P ⊗[ℂ] Q) ⧸ I₂.restrictScalars P) :=
    htor.isScalarTower
  let := F.toAlgebra
  have : Module.Flat (P ⧸ Ideal.span {e}) ((P ⊗[ℂ] Q) ⧸ I₂) := h₂.flat_quotient
  let u := Submodule.Quotient.restrictScalarsEquiv P I₂
  have : Module.Flat (P ⧸ Ideal.span {e}) ((P ⊗[ℂ] Q) ⧸ I₂.restrictScalars P) :=
    Module.Flat.of_linearEquiv
      { u with
        map_smul' := fun r x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact (u.map_smul p x).trans (Algebra.smul_def p (u x)) }
  have : Module.Flat P (R ⊗[ℂ] P) := flat_includeRight R P
  have heA : IsSMulRegular (R ⊗[ℂ] P) e :=
    (_root_.TensorProduct.rid P (R ⊗[ℂ] P)).isSMulRegular_congr e |>.1 (he.lTensor (R ⊗[ℂ] P))
  have hI : algebraMap P (R ⊗[ℂ] P) e ∈ I₁ := he₁
  refine ⟨AlgHom.inf_le_span_sup_mul_of_pushout (f := g) (g := f) (K := I₂) hgf hI, fun a ha => ?_⟩
  exact AlgHom.mem_sup_of_mul_mem_mul_of_pushout (f := g) (g := f) (K := I₂) hgf hI heA ha

/-- **No Tor of the two pulled back loci beyond the first.** -/
theorem exactAt_tensorRight_triple (he : IsSMulRegular P e)
    (h₂ : IsAwayPiece (Algebra.TensorProduct.includeLeft : P →ₐ[ℂ] P ⊗[ℂ] Q).toRingHom
      (Ideal.span {e}) h I₂) {n : ℤ} (hn : n < -1)
    {F : CochainComplex (ModuleCat.{0} (P ⊗[ℂ] (R ⊗[ℂ] Q))) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat (P ⊗[ℂ] (R ⊗[ℂ] Q)) (F.X p))
    (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of _ ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₁.map (firstPairHom R P Q).toRingHom)))
    [QuasiIso π] :
    (((tensorRight (ModuleCat.of (P ⊗[ℂ] (R ⊗[ℂ] Q))
      ((P ⊗[ℂ] (R ⊗[ℂ] Q)) ⧸ I₂.map (secondPairHom R P Q).toRingHom))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj F).ExactAt n := by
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
  refine (CochainComplex.exactAt_tensorRight_of_baseChanges secondPairHom_flat hi eM hF π
    (N₀ := N₀) fun G hG₀ hG ρ hρ => ?_).of_iso
      ((NatIso.mapHomologicalComplex ((tensoringRight _).mapIso eN) _).app _)
  obtain ⟨j, hjs, hj, hjk⟩ := h₂.exists_localization_quotient
  let T := ModuleCat.of P (Localization.Away h)
  have : Module.Flat P T := IsLocalization.flat (Localization.Away h) (Submonoid.powers h)
  let g : T ⟶ (ModuleCat.restrictScalars i).obj N₀ := ModuleCat.ofHom
    (Y := ((ModuleCat.restrictScalars i).obj N₀ : ModuleCat P))
    { toFun := fun t => j t
      map_add' := map_add j
      map_smul' := fun p t => by
        rw [Algebra.smul_def, map_mul, hj]
        exact (Algebra.smul_def (i p) (j t)).symm }
  have heT : IsSMulRegular T e :=
    (TensorProduct.rid P T).isSMulRegular_congr e |>.1 (he.lTensor T)
  have hw : (e • 𝟙 T) ≫ g = 0 := by
    ext t
    exact (hjk (e • t)).2 ⟨t, rfl⟩
  let S := ShortComplex.mk (e • 𝟙 T) g hw
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _
    (fun t => (hjk t).trans ⟨fun ⟨t', h⟩ => ⟨t', h⟩, fun ⟨t', h⟩ => ⟨t', h⟩⟩)
    (fun x y hxy => heT hxy) hjs
  have : Module.Flat P S.X₁ := ‹Module.Flat P T›
  have : Module.Flat P S.X₂ := ‹Module.Flat P T›
  exact CochainComplex.exactAt_tensorRight_of_lt_neg_one hS hG ρ _ hn

end CautisKamnitzer

end
