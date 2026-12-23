import Canon.AlgebraicGeometry.AbelianVariety.Polarization.Sanity
import Canon.AlgebraicGeometry.AbelianVariety.Virtual.BObject
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Ample
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Duals

section

open CategoryTheory Limits
open scoped TensorProduct
universe w

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]
set_option hygiene false in
local notation "𝔽ₚᵃ" => AlgebraicClosure (ZMod p)
set_option hygiene false in
local notation "ℤ₍ₚ₎" => Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- `(id_A)^∨ = id_{A^∨}`. -/
theorem IsogenyCategory.Duality.dualHom_id {K : Type*} [Field K] (D : IsogenyCategory.Duality K)
    (A : IsogenyCategory K ℚ) :
    D.dualHom A A (HomGroup.mk (𝟙 A.toOver)) = HomGroup.mk (𝟙 (D.dual A).toOver) :=
  HomGroup.ext (ComplementaryLemmas.Duals.isTranspose_unique (D.neronSeveri A).isDual
    (D.isTranspose_dualHom _) (ComplementaryLemmas.Duals.isTranspose_id _))

/-- `(g ∘ f)^∨ = f^∨ ∘ g^∨`. -/
theorem IsogenyCategory.Duality.dualHom_comp {K : Type*} [Field K] (D : IsogenyCategory.Duality K)
    {A B C : IsogenyCategory K ℚ} (f : HomGroup A.toOver B.toOver)
    (g : HomGroup B.toOver C.toOver) :
    D.dualHom A C (HomGroup.comp g f) = HomGroup.comp (D.dualHom A B f) (D.dualHom B C g) :=
  HomGroup.ext (ComplementaryLemmas.Duals.isTranspose_unique (D.neronSeveri A).isDual
    (D.isTranspose_dualHom _) (ComplementaryLemmas.Duals.isTranspose_comp
      (D.neronSeveri A).poincare.bundle.2 (D.neronSeveri B).poincare.bundle.2
      (D.neronSeveri C).poincare.bundle.2 (D.isTranspose_dualHom f) (D.isTranspose_dualHom g)))

/-- The canonical maps `κ_A : A → A^∨∨` are natural: `κ_B ∘ f = f^∨∨ ∘ κ_A`. -/
theorem IsogenyCategory.Duality.doubleDual_naturality {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A B : IsogenyCategory K ℚ}
    (f : HomGroup A.toOver B.toOver) :
    HomGroup.comp (D.doubleDual B) f =
      HomGroup.comp (D.dualHom _ _ (D.dualHom A B f)) (D.doubleDual A) :=
  HomGroup.ext (ComplementaryLemmas.Duals.comp_bidual_eq (D.neronSeveri A).poincare.bundle.2
    (D.neronSeveri (D.dual A)).poincare.bundle.2 (D.neronSeveri B).poincare.bundle.2
    (D.neronSeveri (D.dual B)).isDual (D.isBidualityHom_doubleDual A)
    (D.isBidualityHom_doubleDual B) (D.isTranspose_dualHom f) (D.isTranspose_dualHom _))

/-- The dual of an identity is an identity, on `S`-isogenies: `(id_A)^∨ = id_{A^∨}`. -/
theorem IsogenyCategory.Duality.dualMap_id {K : Type*} [Field K] (D : IsogenyCategory.Duality K)
    (S : Type*) [CommRing S] (A : IsogenyCategory K ℚ) :
    D.dualMap S (A := A) (B := A) (𝟙 (A.changeCoeff S)) = 𝟙 ((D.dual A).changeCoeff S) := by
  change LinearMap.lTensor S _ ((1 : S) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) =
    (1 : S) ⊗ₜ[ℤ] HomGroup.mk (𝟙 (D.dual A).toOver)
  rw [LinearMap.lTensor_tmul]
  exact congrArg ((1 : S) ⊗ₜ[ℤ] ·) (D.dualHom_id A)

/-- On `ℚ`-isogenies the dual of a homomorphism `f : A → B` is `1 ⊗ f^∨`, for the inverse image
`f^∨ : Pic⁰(B) → Pic⁰(A)` of sheaves (`ComplementaryLemmas.IsTranspose`). -/
theorem IsogenyCategory.Duality.exists_dualMap_eq {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) (A B : IsogenyCategory K ℚ) (f : HomGroup A.toOver B.toOver) :
    ∃ d : HomGroup (D.dual B).toOver (D.dual A).toOver,
      ComplementaryLemmas.IsTranspose (D.neronSeveri A).poincare.bundle.1
        (D.neronSeveri B).poincare.bundle.1 f.hom d.hom ∧
        D.dualMap ℚ (A := A) (B := B) ((1 : ℚ) ⊗ₜ[ℤ] f) = (1 : ℚ) ⊗ₜ[ℤ] d :=
  ⟨D.dualHom A B f, D.isTranspose_dualHom f, LinearMap.lTensor_tmul _ _ _ _⟩

/-- The map `φ_L : A → A^∨` of an ample sheaf `L` is a polarization. -/
theorem IsogenyCategory.Duality.isPolarization_of_isAmple {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) (A : IsogenyCategory K ℚ) (L : A.toOver.left.Modules)
    (hL : L.IsInvertible) (h : StatementNotions.IsAmple L) :
    D.IsPolarization ((1 : ℚ) ⊗ₜ[ℤ] (D.neronSeveri A).toHom ((D.neronSeveri A).classOf (.mk L hL)) :
      A ⟶ D.dual A) :=
  ⟨(1 : ℚ) ⊗ₜ (D.neronSeveri A).classOf (.mk L hL), ⟨1, one_pos, _, ⟨L, hL, h, rfl⟩, one_smul _ _⟩,
    LinearMap.baseChange_tmul _ _ _⟩

/-- A positive rational multiple of a polarization is a polarization. -/
theorem IsogenyCategory.Duality.isPolarization_smul {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A : IsogenyCategory K ℚ} {φ : A ⟶ D.dual A} {q : ℚ}
    (hφ : D.IsPolarization φ) (hq : 0 < q) : D.IsPolarization (q • φ) := by
  obtain ⟨x, hx, rfl⟩ := hφ
  exact ⟨q • x, ComplementaryLemmas.NeronSeveriAmple.isPolarization_smul _ hx hq, map_smul _ _ _⟩

/-- A polarization is symmetric: `φ^∨ ∘ κ_A = φ`. -/
theorem IsogenyCategory.Duality.isSymmetric_of_isPolarization {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A : IsogenyCategory K ℚ} {φ : A ⟶ D.dual A}
    (hφ : D.IsPolarization φ) : D.IsSymmetric φ := by
  obtain ⟨n, L, hL, -, -, rfl⟩ := ComplementaryLemmas.Duals.exists_eq_smul_toHom hφ
  let N := D.neronSeveri A
  let f : HomGroup A.toOver (D.dual A).toOver := N.toHom (N.classOf (.mk L hL))
  have h : HomGroup.mk ((D.doubleDual A).hom ≫ (D.dualHom A (D.dual A) f).hom) = f :=
    HomGroup.ext (ComplementaryLemmas.Duals.comp_transpose_eq N.isDual
      (D.neronSeveri (D.dual A)).poincare.bundle.2 (D.isBidualityHom_doubleDual A) hL
      (N.isPolarizationHom L hL) (D.isTranspose_dualHom f))
  have e : D.dualMap ℚ (A := A) (B := D.dual A) ((n : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] f)) =
      (n : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] D.dualHom A (D.dual A) f) := by
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact LinearMap.lTensor_tmul _ _ _ _
  unfold IsogenyCategory.Duality.IsSymmetric
  exact (congrArg _ e).trans ((Linear.comp_smul A _ _ _ _ _).trans (congrArg _
    ((ComplementaryLemmas.Duals.tmul_comp_tmul _ _).trans (congrArg _ h))))

/-- **Polarizations restrict to polarizations.** For an abelian subvariety `f : A → B`, and more
generally for a homomorphism `f` with finite kernel, `f^∨ ∘ φ ∘ f` is a polarization of `A` for a
polarization `φ` of `B`. -/
theorem IsogenyCategory.Duality.isPolarization_comp {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A B : IsogenyCategory K ℚ} (f : HomGroup A.toOver B.toOver)
    [IsAffineHom f.hom.left] {φ : B ⟶ D.dual B} (hφ : D.IsPolarization φ) :
    D.IsPolarization (((1 : ℚ) ⊗ₜ[ℤ] f : A ⟶ B) ≫ φ ≫
      D.dualMap ℚ (A := A) (B := B) ((1 : ℚ) ⊗ₜ[ℤ] f)) := by
  rw [show D.dualMap ℚ (A := A) (B := B) ((1 : ℚ) ⊗ₜ[ℤ] f) = (1 : ℚ) ⊗ₜ[ℤ] D.dualHom A B f from
    LinearMap.lTensor_tmul _ _ _ _]
  exact ComplementaryLemmas.Duals.exists_homQ_comp f (D.isTranspose_dualHom f) hφ

/-- The dual of `-f` is `-f^∨`. -/
theorem IsogenyCategory.Duality.dualMap_neg {K : Type*} [Field K] (D : IsogenyCategory.Duality K)
    (S : Type*) [CommRing S] {A B : IsogenyCategory K ℚ} (f : A.changeCoeff S ⟶ B.changeCoeff S) :
    D.dualMap S (-f) = -D.dualMap S f :=
  map_neg (LinearMap.lTensor S (D.dualHom A B).toIntLinearMap) f

/-- Every `A` has a polarization, an isogeny `λ : A ≅ A^∨` (the cone is nonempty). -/
theorem IsogenyCategory.Duality.exists_polarization {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) (A : IsogenyCategory K ℚ) :
    ∃ φ : A ≅ D.dual A, D.IsPolarization φ.hom := by
  obtain ⟨φ, hφ⟩ := D.exists_isPolarization A
  have := D.isIso_of_isPolarization hφ
  exact ⟨asIso φ, hφ⟩

/-- For `A ≠ 0` the Rosati positivity of a polarization at `f = 1` gives `Tr(id) > 0`. -/
theorem IsogenyCategory.Duality.trace_id_pos_of_isPolarization {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A : IsogenyCategory K ℚ} {φ : A ⟶ D.dual A} [IsIso φ]
    (hφ : D.IsPolarization φ) (hA : 𝟙 A ≠ 0) :
    0 < LinearMap.trace ℚ (End A) LinearMap.id := by
  have h := D.trace_rosati_pos φ hφ 1 hA
  change 0 < LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ (1 * End.of (φ ≫
    D.dualMap ℚ (A := A) (B := A) (𝟙 (A.changeCoeff ℚ)) ≫ inv φ))) at h
  rw [D.dualMap_id ℚ A] at h
  change 0 < LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ (1 * End.of (φ ≫
    𝟙 (D.dual A) ≫ inv φ))) at h
  rw [Category.id_comp, IsIso.hom_inv_id, one_mul] at h
  rwa [← LinearMap.mulLeft_one ℚ (End A)]

/-- The negative of a polarization is not one (for `A ≠ 0`): by the cone law at `z = 1`. -/
theorem IsogenyCategory.Duality.not_isPolarization_neg {K : Type*} [Field K]
    (D : IsogenyCategory.Duality K) {A : IsogenyCategory K ℚ} {φ : A ⟶ D.dual A}
    (hφ : D.IsPolarization φ) (hA : 𝟙 A ≠ 0) : ¬ D.IsPolarization (-φ) := by
  have := D.isIso_of_isPolarization hφ
  have : IsIso (-φ) := ⟨⟨-inv φ, by simp only [Preadditive.neg_comp_neg, IsIso.hom_inv_id],
    by simp only [Preadditive.neg_comp_neg, IsIso.inv_hom_id]⟩⟩
  have hsym : ((1 : ℚ) ⊗ₜ[ℤ] D.doubleDual A : A ⟶ D.dual (D.dual A)) ≫
      (LinearMap.lTensor ℚ (D.dualHom A (D.dual A)).toIntLinearMap (-φ) :
        D.dual (D.dual A) ⟶ D.dual A) = -φ := by
    rw [map_neg, Preadditive.comp_neg]
    exact congrArg Neg.neg (D.isSymmetric_of_isPolarization hφ)
  intro hneg
  have h := (D.isPolarization_iff_trace_pos φ (-φ) hφ hsym).mp hneg 1 hA
  have h1 : (LinearMap.lTensor ℚ (D.dualHom A A).toIntLinearMap (1 : End A) :
      D.dual A ⟶ D.dual A) = 𝟙 (D.dual A) := D.dualMap_id ℚ A
  rw [h1, Category.id_comp, IsIso.hom_inv_id, Preadditive.neg_comp, IsIso.hom_inv_id] at h
  change 0 < LinearMap.trace ℚ (End A) (LinearMap.mulLeft ℚ ((1 : End A) * -1 * 1)) at h
  have hm : LinearMap.mulLeft ℚ ((1 : End A) * -1 * 1) = -LinearMap.id :=
    LinearMap.ext fun x => by
      rw [LinearMap.mulLeft_apply, one_mul, mul_one, neg_one_mul]; rfl
  rw [hm, map_neg, neg_pos] at h
  exact absurd (D.trace_id_pos_of_isPolarization hφ hA) (not_lt.mpr h.le)

/-- Change of coefficients sends identities to identities: `1 ⊗ id_A = id_A`. -/
theorem IsogenyCategory.baseChangeHom_id {K : Type*} [Field K] (S : Type*) [CommRing S]
    [Algebra ℚ S] (A : IsogenyCategory K ℚ) :
    IsogenyCategory.baseChangeHom S (𝟙 A) = 𝟙 (A.changeCoeff S) := by
  change LinearMap.rTensor _ _ ((1 : ℚ) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) =
    (1 : S) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)
  rw [LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) (map_one (algebraMap ℚ S))

/-- The Galois action is `σ`-semilinear: `σ(z f) = σ(z) σ(f)`. -/
theorem IsogenyCategory.galoisAct_smul {K : Type*} [Field K] {S : Type*} [CommRing S]
    (σ : S →+* S) {A B : IsogenyCategory K S} (z : S) :
    ∀ f : A ⟶ B, IsogenyCategory.galoisAct σ (z • f) = σ z • IsogenyCategory.galoisAct σ f := by
  intro (f : S ⊗[ℤ] HomGroup A.toOver B.toOver)
  induction f using TensorProduct.induction_on with
  | zero => simp [IsogenyCategory.galoisAct]
  | tmul x g =>
    show LinearMap.rTensor _ _ ((z • x) ⊗ₜ[ℤ] g) = (σ z • σ x) ⊗ₜ[ℤ] g
    rw [LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[ℤ] g) (map_mul σ z x)
  | add x y hx hy =>
    simp only [smul_add, IsogenyCategory.galoisAct, map_add] at hx hy ⊢; rw [hx, hy]

/-- The Galois action fixes identities, `σ(id_A) = id_A`. -/
theorem IsogenyCategory.galoisAct_id {K : Type*} [Field K] {S : Type*} [CommRing S] (σ : S →+* S)
    (A : IsogenyCategory K S) : IsogenyCategory.galoisAct σ (𝟙 A) = 𝟙 A := by
  change LinearMap.rTensor _ _ ((1 : S) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) =
    (1 : S) ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)
  rw [LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[ℤ] HomGroup.mk (𝟙 A.toOver)) (map_one σ)

/-- The Galois action is compatible with composition: `σ(g ∘ f) = σ(g) ∘ σ(f)`. -/
theorem IsogenyCategory.galoisAct_comp {K : Type*} [Field K] {S : Type*} [CommRing S]
    (σ : S →+* S) {A B C : IsogenyCategory K S} (f : A ⟶ B) (g : B ⟶ C) :
    IsogenyCategory.galoisAct σ (f ≫ g) =
      IsogenyCategory.galoisAct σ f ≫ IsogenyCategory.galoisAct σ g := by
  change LinearMap.rTensor _ _ (IsogenyCategory.compR g f) =
    IsogenyCategory.compR (LinearMap.rTensor _ _ g) (LinearMap.rTensor _ _ f)
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => induction g using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul t b =>
      rw [IsogenyCategory.compR_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, IsogenyCategory.compR_tmul]
      exact congrArg (· ⊗ₜ[ℤ] HomGroup.mk (a.hom ≫ b.hom)) (map_mul σ t s)

/-- The Galois action of a composite `σ ∘ τ` of ring endomorphisms is `σ(τ(f))`. -/
theorem IsogenyCategory.galoisAct_ringHom_comp {K : Type*} [Field K] {S : Type*} [CommRing S]
    (σ τ : S →+* S) {A B : IsogenyCategory K S} (f : A ⟶ B) :
    IsogenyCategory.galoisAct (σ.comp τ) f =
      IsogenyCategory.galoisAct σ (IsogenyCategory.galoisAct τ f) := by
  change LinearMap.rTensor _ _ f = LinearMap.rTensor _ _ (LinearMap.rTensor _ _ f)
  rw [← LinearMap.rTensor_comp_apply]
  rfl

/-- The Galois action is an action of `Gal(Ω/ℚ)`: `(στ)(f) = σ(τ(f))`. -/
theorem IsogenyCategory.galoisAct_mul {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (σ τ : Ω ≃ₐ[ℚ] Ω) {A B : IsogenyCategory K Ω} (f : A ⟶ B) :
    IsogenyCategory.galoisAct ((σ * τ : Ω ≃ₐ[ℚ] Ω) : Ω →+* Ω) f =
      IsogenyCategory.galoisAct (σ : Ω →+* Ω) (IsogenyCategory.galoisAct (τ : Ω →+* Ω) f) :=
  IsogenyCategory.galoisAct_ringHom_comp (σ : Ω →+* Ω) (τ : Ω →+* Ω) f

/-- Change of coefficients along a ring map `φ : R → S` respects composition,
`φ(g ∘ f) = φ(g) ∘ φ(f)`. -/
theorem IsogenyCategory.rTensor_comp {K : Type*} [Field K] {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) {A B C : IsogenyCategory K R} (f : A ⟶ B) (g : B ⟶ C) :
    @Eq ((⟨A.toOver⟩ : IsogenyCategory K S) ⟶ ⟨C.toOver⟩)
      (LinearMap.rTensor (HomGroup A.toOver C.toOver) φ.toAddMonoidHom.toIntLinearMap (f ≫ g))
      (CategoryStruct.comp (X := (⟨A.toOver⟩ : IsogenyCategory K S)) (Y := ⟨B.toOver⟩)
        (Z := ⟨C.toOver⟩)
        (LinearMap.rTensor (HomGroup A.toOver B.toOver) φ.toAddMonoidHom.toIntLinearMap f)
        (LinearMap.rTensor (HomGroup B.toOver C.toOver) φ.toAddMonoidHom.toIntLinearMap g)) := by
  change LinearMap.rTensor (HomGroup A.toOver C.toOver) φ.toAddMonoidHom.toIntLinearMap
      (IsogenyCategory.compR (A := A) (B := B) (C := C) g f) =
    IsogenyCategory.compR (A := (⟨A.toOver⟩ : IsogenyCategory K S)) (B := ⟨B.toOver⟩)
      (C := ⟨C.toOver⟩)
      (LinearMap.rTensor (HomGroup B.toOver C.toOver) φ.toAddMonoidHom.toIntLinearMap g)
      (LinearMap.rTensor (HomGroup A.toOver B.toOver) φ.toAddMonoidHom.toIntLinearMap f)
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => induction g using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul t b =>
      rw [IsogenyCategory.compR_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, IsogenyCategory.compR_tmul]
      exact congrArg (· ⊗ₜ[ℤ] HomGroup.mk (a.hom ≫ b.hom)) (map_mul φ t s)

/-- The morphisms are `ℚ`-isogenies, not merely prime-to-`p` ones (the objects `(A, u)` are the
prime-to-`p` virtual abelian varieties): `p` is invertible in `End(A)`. -/
theorem VirtualAbelianVariety.UpToIsogeny.isUnit_natCast {r : ℕ+}
    (X : VirtualAbelianVariety.UpToIsogeny p r) : IsUnit (p : End X.obj.obj.a) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← map_natCast (algebraMap ℚ (End X.obj.obj.a)) p]
  exact (isUnit_iff_ne_zero.mpr hp).map _

/-- The objects have prime-to-`p` `u`, so the Frobenius `π_A = u ∘ Φ_r` is `p`-integral: the image
`1 ⊗ π₀` of an endomorphism `π₀` of `A` in `IsogenyCategory 𝔽ₚᵃ ℤ₍ₚ₎` (unlike `π_A ∘ σ(α/ᾱ)` on an
ordinary `E` over `𝔽_p`, `α` its Frobenius, whose `α²/ᾱ` is not `p`-integral). -/
theorem VirtualAbelianVariety.UpToIsogeny.exists_frob_eq_rTensor {r : ℕ+}
    (X : VirtualAbelianVariety.UpToIsogeny p r) :
    ∃ π₀ : X.obj.obj.a.changeCoeff ℤ₍ₚ₎ ⟶ X.obj.obj.a.changeCoeff ℤ₍ₚ₎,
      LinearMap.rTensor _ (localizationToRat p).toAddMonoidHom.toIntLinearMap π₀ =
        Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj := by
  obtain ⟨u, hu⟩ := X.property
  refine ⟨(IsogenyCategory.relativeFrobenius p r).app _ ≫ u.hom, ?_⟩
  change _ = (IsogenyCategory.relativeFrobenius p r).app X.obj.obj.a ≫ X.obj.obj.str
  rw [← hu]
  refine (IsogenyCategory.rTensor_comp (localizationToRat p) _ _).trans ?_
  congr 1
  change (localizationToRat p 1) ⊗ₜ[ℤ] _ = (1 : ℚ) ⊗ₜ[ℤ] _
  rw [map_one]
  rfl

/-- The constant of a `c`-polarization is determined by `λ` (for `A ≠ 0`). -/
theorem VirtualAbelianVariety.CPolarization.c_eq {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c c' : ℚ}
    {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X)
    (P' : VirtualAbelianVariety.CPolarization D c' X)
    (h : P.pol = P'.pol) (hX : 𝟙 X.obj.obj.a ≠ 0) : c = c' := by
  have h1 := P.rosati
  rw [h, P'.rosati] at h1
  by_contra hc
  apply hX
  have hcc : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  rw [← inv_smul_smul₀ hcc (𝟙 X.obj.obj.a), sub_smul, h1, sub_self, smul_zero]

/-- `π_A ∘ λ⁻¹ ∘ π_A^∨ = c λ⁻¹`, the inverse-free form of `π_A π_A^* = c`. -/
theorem VirtualAbelianVariety.CPolarization.dualMap_frob_comp {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X) :
    D.dualMap ℚ (A := X.obj.obj.a) (B := X.obj.obj.a)
        (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) ≫
      P.pol.inv ≫ Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj =
    c • P.pol.inv := by
  have h := congrArg (P.pol.inv ≫ ·) P.rosati
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_smul, Category.comp_id] at h
  exact h

/-- For `A ≠ 0` the Rosati positivity law at `f = 1` gives `Tr(id_{End A}) > 0`. -/
theorem VirtualAbelianVariety.CPolarization.trace_id_pos {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X) (hX : 𝟙 X.obj.obj.a ≠ 0) :
    0 < LinearMap.trace ℚ (End X.obj.obj.a) LinearMap.id := by
  have h := D.trace_rosati_pos P.pol.hom P.isPolarization 1 hX
  change 0 < LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ (1 * End.of (P.pol.hom ≫
    D.dualMap ℚ (A := X.obj.obj.a) (B := X.obj.obj.a) (𝟙 (X.obj.obj.a.changeCoeff ℚ)) ≫
      inv P.pol.hom))) at h
  rw [D.dualMap_id ℚ X.obj.obj.a] at h
  change 0 < LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ (1 * End.of (P.pol.hom ≫
    𝟙 (D.dual X.obj.obj.a) ≫ inv P.pol.hom))) at h
  rw [Category.id_comp, IsIso.hom_inv_id, one_mul] at h
  rwa [← LinearMap.mulLeft_one ℚ (End X.obj.obj.a)]

/-- `Tr(π_A π_A^*) = c · Tr(id_{End A})`, by `π_A π_A^* = c`. -/
theorem VirtualAbelianVariety.CPolarization.trace_rosati_frob {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X) :
    LinearMap.trace ℚ (End X.obj.obj.a) (LinearMap.mulLeft ℚ
      (End.of (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) *
        End.of (P.pol.hom ≫ (LinearMap.lTensor ℚ (D.dualHom X.obj.obj.a X.obj.obj.a).toIntLinearMap
          (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) :
            D.dual X.obj.obj.a ⟶ D.dual X.obj.obj.a) ≫ inv P.pol.hom))) =
      c * LinearMap.trace ℚ (End X.obj.obj.a) LinearMap.id := by
  have h :
      End.of (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) *
        End.of (P.pol.hom ≫ (LinearMap.lTensor ℚ (D.dualHom X.obj.obj.a X.obj.obj.a).toIntLinearMap
          (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj) :
            D.dual X.obj.obj.a ⟶ D.dual X.obj.obj.a) ≫ inv P.pol.hom) =
        c • (1 : End X.obj.obj.a) := by
    rw [End.mul_def, IsIso.Iso.inv_hom]
    exact P.rosati
  have h2 : LinearMap.mulLeft ℚ (c • (1 : End X.obj.obj.a)) = c • LinearMap.id :=
    LinearMap.ext fun x => by rw [LinearMap.mulLeft_apply, smul_mul_assoc, one_mul]; rfl
  rw [h, h2, map_smul, smul_eq_mul]

/-- `c ≥ 0` for `A ≠ 0` (Rosati positivity). -/
theorem VirtualAbelianVariety.CPolarization.nonneg {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X) (hX : 𝟙 X.obj.obj.a ≠ 0) : 0 ≤ c := by
  have ht := P.trace_id_pos hX
  by_cases hπ : Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj = 0
  · have h := P.rosati
    rw [hπ, Limits.comp_zero] at h
    have hc : c = 0 := by
      by_contra hc
      exact hX (by rw [← inv_smul_smul₀ hc (𝟙 X.obj.obj.a), ← h, smul_zero])
    exact hc.ge
  · have h := D.trace_rosati_pos P.pol.hom P.isPolarization _ hπ
    rw [P.trace_rosati_frob] at h
    exact ((mul_pos_iff_of_pos_right ht).mp h).le

/-- `c > 0` for `A ≠ 0` with `π_A ≠ 0` (Rosati positivity; source p. 403). -/
theorem VirtualAbelianVariety.CPolarization.pos {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {X : VirtualAbelianVariety.UpToIsogeny p r}
    (P : VirtualAbelianVariety.CPolarization D c X) (hX : 𝟙 X.obj.obj.a ≠ 0)
    (hπ : Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X.obj ≠ 0) :
    0 < c := by
  have h := D.trace_rosati_pos P.pol.hom P.isPolarization _ hπ
  rw [P.trace_rosati_frob] at h
  exact (mul_pos_iff_of_pos_right (P.trace_id_pos hX)).mp h

/-- A `c`-polarized `(A, λ, i)` is in particular a symmetrized `(A, λ, i)`. -/
theorem CPolarizedVirtualBAbelianVariety.exists_symmetrized {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B]
    (X : CPolarizedVirtualBAbelianVariety D c r B) :
    ∃ Y : SymmetrizedVirtualBAbelianVariety D r B,
      Y.toVirtualB = X.toVirtualB ∧ HEq Y.sym X.toCPolarization.pol :=
  ⟨⟨X.toVirtualB, X.toCPolarization.pol,
    D.isSymmetric_of_isPolarization X.toCPolarization.isPolarization, X.pol_comm⟩, rfl, HEq.rfl⟩

/-- A symmetrization need not be positive: `(A', -ι, i')` is again a symmetrization. -/
theorem SymmetrizedVirtualBAbelianVariety.exists_neg {D : IsogenyCategory.Duality 𝔽ₚᵃ} {r : ℕ+}
    {B : Type} [Ring B] [Algebra ℚ B] [StarRing B] (Y : SymmetrizedVirtualBAbelianVariety D r B) :
    ∃ Y' : SymmetrizedVirtualBAbelianVariety D r B,
      Y'.toVirtualB = Y.toVirtualB ∧ HEq Y'.sym.hom (-Y.sym.hom) := by
  refine ⟨{ toVirtualB := Y.toVirtualB
            sym := { hom := -Y.sym.hom, inv := -Y.sym.inv
                     hom_inv_id := by rw [Preadditive.neg_comp_neg, Iso.hom_inv_id]
                     inv_hom_id := by rw [Preadditive.neg_comp_neg, Iso.inv_hom_id] }
            isSymmetric := ?_
            sym_comm := fun b => ?_ }, rfl, HEq.rfl⟩
  · have h := Y.isSymmetric
    simp only [IsogenyCategory.Duality.IsSymmetric] at h ⊢
    rw [IsogenyCategory.Duality.dualMap_neg, Preadditive.comp_neg, h]
  · rw [Preadditive.comp_neg, Preadditive.neg_comp, Y.sym_comm b]

/-- `i(0) = 0`: the action of a `B`-object is additive, not merely multiplicative. -/
theorem VirtualBAbelianVariety.act_zero {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) : X.act 0 = 0 := by
  change (X.obj.ρ 0).hom.hom.f = 0
  rw [show X.obj.ρ 0 = 0 from (CategoryTheory.BObject.act X).map_zero]
  rfl

/-- `i(a + b) = i(a) + i(b)`. -/
theorem VirtualBAbelianVariety.act_add {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) (a b : B) : X.act (a + b) = X.act a + X.act b := by
  change (X.obj.ρ (a + b)).hom.hom.f = (X.obj.ρ a).hom.hom.f + (X.obj.ρ b).hom.hom.f
  rw [X.property.map_add a b]
  rfl

/-- `i(1) = 1`. -/
theorem VirtualBAbelianVariety.act_one {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) : X.act 1 = 1 := by
  unfold VirtualBAbelianVariety.act
  rw [map_one]
  rfl

/-- `i(-a) = -i(a)`. -/
theorem VirtualBAbelianVariety.act_neg {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) (a : B) : X.act (-a) = -X.act a := by
  rw [eq_neg_iff_add_eq_zero, ← X.act_add, neg_add_cancel, X.act_zero]

/-- `i` is `ℚ`-linear: `i(q · 1) = q · id_A` (the `B`-objects of §3 are `ℚ`-algebra actions). -/
theorem VirtualBAbelianVariety.act_algebraMap {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) (q : ℚ) : X.act (algebraMap ℚ B q) = q • 𝟙 X.av := by
  change (X.obj.ρ (algebraMap ℚ B q)).hom.hom.f = q • 𝟙 X.av
  rw [X.property.commutes q, Algebra.algebraMap_eq_smul_one]
  rfl

/-- `i(b)` is an endomorphism of the virtual abelian variety: `u ∘ σ^r(i(b)) = i(b) ∘ u`. -/
theorem VirtualBAbelianVariety.act_comm_str {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (X : VirtualBAbelianVariety p r B) (b : B) :
    (IsogenyCategory.twist (iterateFrobenius 𝔽ₚᵃ p r)).map (X.act b) ≫ X.obj.V.obj.obj.str =
      X.obj.V.obj.obj.str ≫ X.act b :=
  (X.obj.ρ b).hom.hom.h

/-- `𝒴_{r,c}^B` is a `ℚ`-linear category (so its `F`-linear structure and semisimplicity are
stateable). -/
theorem CPolarizableVirtualBAbelianVariety.nonempty_linear {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] :
    Nonempty (Linear ℚ (CPolarizableVirtualBAbelianVariety D c r B)) :=
  ⟨inferInstance⟩

/-- The forgetful functor `𝒴_{r,c}^B ⥤ 𝒴_{r,c}`, `(A, i) ↦ A`, is faithful. -/
theorem CPolarizableVirtualBAbelianVariety.faithful_forget {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] :
    (ObjectProperty.ι _ ⋙ CategoryTheory.BObject.forget ℚ B _ :
      CPolarizableVirtualBAbelianVariety D c r B ⥤
        VirtualAbelianVariety.UpToIsogeny p r).Faithful := by
  have : (CategoryTheory.BObject.forget ℚ B (VirtualAbelianVariety.UpToIsogeny p r)).Faithful := by
    unfold CategoryTheory.BObject.forget; infer_instance
  infer_instance

/-- Degenerate case: for `B` the zero ring every object of `𝒴_{r,c}^B` is zero, `𝟙 = 0`. -/
theorem CPolarizableVirtualBAbelianVariety.id_eq_zero_of_subsingleton
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    [Subsingleton B] (X : CPolarizableVirtualBAbelianVariety D c r B) : 𝟙 X = 0 := by
  have h : X.obj.obj.ρ 1 = X.obj.obj.ρ 0 := congrArg X.obj.obj.ρ (Subsingleton.elim 1 0)
  rw [map_one, show X.obj.obj.ρ 0 = 0 from (CategoryTheory.BObject.act X.obj).map_zero] at h
  exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Action.Hom.ext h))

/-- Degenerate case: for `c < 0`, every object of `𝒴_{r,c}^B` has `A = 0` (`c`-polarizable forces
`c ≥ 0` when `A ≠ 0`). -/
theorem CPolarizableVirtualBAbelianVariety.id_av_eq_zero_of_neg
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    (hc : c < 0) (X : CPolarizableVirtualBAbelianVariety D c r B) : 𝟙 X.obj.av = 0 := by
  obtain ⟨P⟩ := X.property
  by_contra hX
  exact absurd (P.nonneg hX) (not_le.mpr hc)

/-- Degenerate case: for `π` transcendental over `F` no object is an `X_π`. -/
theorem CPolarizableVirtualBAbelianVariety.not_isSimpleOfCNumber_of_not_isIntegral
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Algebra F B] {π : Ω}
    (hπ : ¬ _root_.IsIntegral F π) (X : CPolarizableVirtualBAbelianVariety D c r B) :
    ¬ X.IsSimpleOfCNumber (F := F) π :=
  fun h => hπ h.2.1

/-- `X_π` depends on `π` only up to `F`-conjugacy. -/
theorem CPolarizableVirtualBAbelianVariety.isSimpleOfCNumber_iff_of_minpoly_eq
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Algebra F B] {π π' : Ω}
    (h : minpoly F π = minpoly F π') (X : CPolarizableVirtualBAbelianVariety D c r B) :
    X.IsSimpleOfCNumber (F := F) π ↔ X.IsSimpleOfCNumber (F := F) π' := by
  unfold CPolarizableVirtualBAbelianVariety.IsSimpleOfCNumber
  rw [← minpoly.ne_zero_iff, ← minpoly.ne_zero_iff (x := π'), h]

/-- Easiest instance: for `π = a ∈ F`, `X` is an `X_a` iff it is simple with `π_X = i(a)`. -/
theorem CPolarizableVirtualBAbelianVariety.isSimpleOfCNumber_algebraMap_iff
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Algebra F B] (a : F)
    (X : CPolarizableVirtualBAbelianVariety D c r B) :
    X.IsSimpleOfCNumber (F := F) (algebraMap F Ω a) ↔ Simple X ∧
      End.of (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r)
        X.obj.obj.V.obj) = X.obj.act (algebraMap F B a) := by
  unfold CPolarizableVirtualBAbelianVariety.IsSimpleOfCNumber
  rw [minpoly.eq_X_sub_C Ω a, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.sum_add_index,
    Polynomial.sum_X_index, Polynomial.sum_C_index]
  · simp only [isIntegral_algebraMap, true_and, map_one, X.obj.act_one, one_mul, pow_one,
      pow_zero, mul_one, map_neg, X.obj.act_neg, ← sub_eq_add_neg, sub_eq_zero]
  · simp [X.obj.act_zero]
  · simp [X.obj.act_zero]
  · simp [X.obj.act_zero]
  · intro n x y
    simp only [map_add, X.obj.act_add, add_mul]

/-- Over `Ω = ℚ`, `(A, λ, i)` is `ℚ`-isogenous to its own symmetrization by `f = id`, `d = 1`. -/
theorem CPolarizedVirtualBAbelianVariety.nonempty_qIsogeny_self {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B]
    (X : CPolarizedVirtualBAbelianVariety D c r B) :
    Nonempty (X.QIsogeny ℚ
      ⟨X.toVirtualB, X.toCPolarization.pol,
        D.isSymmetric_of_isPolarization X.toCPolarization.isPolarization, X.pol_comm⟩) :=
  ⟨{ iso := Iso.refl _
     comm_str := by
       rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
     comm_act := fun b => by simp
     scalar := 1
     pullback := by simp [IsogenyCategory.Duality.dualMap_id] }⟩

/-- Degenerate case: for `B` the zero ring every symmetrized `(A', ι, i')` has `A' = 0`, `𝟙 = 0`
(`i'(1) = 1` and `i'(0) = 0`). -/
theorem SymmetrizedVirtualBAbelianVariety.id_av_eq_zero_of_subsingleton
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B]
    [Subsingleton B] (Y : SymmetrizedVirtualBAbelianVariety D r B) : 𝟙 Y.toVirtualB.av = 0 := by
  have h := Y.toVirtualB.act_one
  rw [Subsingleton.elim (1 : B) 0, Y.toVirtualB.act_zero] at h
  exact h.symm

/-- The scalar `d` of a `ℚ̄`-isogeny is determined by `f` (for `A ≠ 0`): `f^*(ι) = dλ = d'λ`
forces `d = d'`. -/
theorem CPolarizedVirtualBAbelianVariety.QIsogeny.scalar_eq_of_iso_eq
    {D : IsogenyCategory.Duality 𝔽ₚᵃ} {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B]
    [StarRing B] {Ω : Type w} [Field Ω] [Algebra ℚ Ω] {X : CPolarizedVirtualBAbelianVariety D c r B}
    {Y : SymmetrizedVirtualBAbelianVariety D r B} (f g : X.QIsogeny Ω Y) (h : f.iso = g.iso)
    (hX : 𝟙 (X.toVirtualB.av.changeCoeff Ω) ≠ 0) : f.scalar = g.scalar := by
  have h1 := f.pullback
  rw [h, g.pullback] at h1
  have e : IsogenyCategory.baseChangeHom Ω X.toCPolarization.pol.hom ≫
      IsogenyCategory.baseChangeHom Ω X.toCPolarization.pol.inv =
        𝟙 (X.toVirtualB.av.changeCoeff Ω) := by
    refine (IsogenyCategory.rTensor_comp (algebraMap ℚ Ω) X.toCPolarization.pol.hom
      X.toCPolarization.pol.inv).symm.trans ?_
    rw [Iso.hom_inv_id]
    exact IsogenyCategory.baseChangeHom_id Ω _
  have h2 := congrArg (· ≫ IsogenyCategory.baseChangeHom Ω X.toCPolarization.pol.inv) h1
  simp only [Linear.smul_comp] at h2
  rw [e] at h2
  have h3 : ((g.scalar : Ω) - f.scalar) • 𝟙 (X.toVirtualB.av.changeCoeff Ω) = 0 := by
    rw [sub_smul, h2, sub_self]
  by_contra hne
  have hd : (g.scalar : Ω) - f.scalar ≠ 0 :=
    sub_ne_zero.mpr fun e => hne (Units.ext e.symm)
  exact hX (by rw [← inv_smul_smul₀ hd (𝟙 (X.toVirtualB.av.changeCoeff Ω)), h3, smul_zero])

/-- `f ∘ a_σ = σ(f)`: the cocycle is `a_σ = f⁻¹ ∘ σ(f)`. -/
theorem CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle_comp {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B] {Ω : Type w} [Field Ω]
    [Algebra ℚ Ω] {X : CPolarizedVirtualBAbelianVariety D c r B}
    {Y : SymmetrizedVirtualBAbelianVariety D r B} (f : X.QIsogeny Ω Y) (σ : Ω ≃ₐ[ℚ] Ω) :
    f.cocycle σ ≫ f.iso.hom = IsogenyCategory.galoisAct (σ : Ω →+* Ω) f.iso.hom := by
  simp [CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle]

/-- `a_1 = 1`: the cocycle is trivial at the identity of `Gal(Ω/ℚ)`. -/
theorem CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle_one {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B] {Ω : Type w} [Field Ω]
    [Algebra ℚ Ω] {X : CPolarizedVirtualBAbelianVariety D c r B}
    {Y : SymmetrizedVirtualBAbelianVariety D r B} (f : X.QIsogeny Ω Y) : f.cocycle 1 = 𝟙 _ := by
  have h : (((1 : Ω ≃ₐ[ℚ] Ω) : Ω →+* Ω).toAddMonoidHom.toIntLinearMap : Ω →ₗ[ℤ] Ω) =
      LinearMap.id := LinearMap.ext fun _ => rfl
  simp only [CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle, IsogenyCategory.galoisAct, h,
    LinearMap.rTensor_id_apply]
  exact f.iso.hom_inv_id

/-- The 1-cocycle identity `a_{στ} = a_σ σ(a_τ)`, i.e. `f.cocycle (σ τ) = σ(a_τ) ≫ a_σ`. -/
theorem CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle_mul {D : IsogenyCategory.Duality 𝔽ₚᵃ}
    {c : ℚ} {r : ℕ+} {B : Type} [Ring B] [Algebra ℚ B] [StarRing B] {Ω : Type w} [Field Ω]
    [Algebra ℚ Ω] {X : CPolarizedVirtualBAbelianVariety D c r B}
    {Y : SymmetrizedVirtualBAbelianVariety D r B} (f : X.QIsogeny Ω Y) (σ τ : Ω ≃ₐ[ℚ] Ω) :
    f.cocycle (σ * τ) =
      IsogenyCategory.galoisAct (σ : Ω →+* Ω) (f.cocycle τ) ≫ f.cocycle σ := by
  simp only [CPolarizedVirtualBAbelianVariety.QIsogeny.cocycle, IsogenyCategory.galoisAct_mul,
    IsogenyCategory.galoisAct_comp, Category.assoc]
  rw [← Category.assoc (IsogenyCategory.galoisAct _ f.iso.inv),
    ← IsogenyCategory.galoisAct_comp, Iso.inv_hom_id, IsogenyCategory.galoisAct_id,
    Category.id_comp]

end AlgebraicGeometry

namespace AlgebraicGeometry.BObjectSanity

open MonoidalCategory

/-- The fixed field `𝔽̄₂` of the degenerate witnesses. -/
abbrev F2bar : Type := AlgebraicClosure (ZMod 2)

/-- The zero abelian variety `Spec K` (the unit group scheme over `K`), up to `R`-isogeny. -/
noncomputable def zeroAV (K : Type) [Field K] (R : Type) [CommRing R] : IsogenyCategory K R where
  toOver := 𝟙_ (Over (Spec (.of K)))
  isProper := by change IsProper (𝟙 _); infer_instance
  geometricallyIntegral := by
    rw [geometricallyIntegral_iff, geometrically]
    intro L _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso (inst := inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
    have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint L)⟩
    exact isIntegral_of_isOpenImmersion snd

instance (K : Type) [Field K] (R : Type) [CommRing R] : IsIso (zeroAV K R).toOver.hom := by
  change IsIso (𝟙 _); infer_instance

/-- Homomorphisms into a group scheme whose structure map is an isomorphism are unique. -/
theorem subsingleton_homGroup {K : Type} [Field K] {R R' : Type} [CommRing R] [CommRing R']
    (A : IsogenyCategory K R) (B : IsogenyCategory K R') [IsIso B.toOver.hom] :
    Subsingleton (HomGroup A.toOver B.toOver) :=
  ⟨fun f g => HomGroup.ext (Over.OverMorphism.ext ((cancel_mono B.toOver.hom).1
    ((Over.w f.hom).trans (Over.w g.hom).symm)))⟩

/-- `Hom_R(A, B) = 0` when the structure map of `B` is an isomorphism. -/
theorem subsingleton_hom {K : Type} [Field K] {R : Type} [CommRing R]
    (A B : IsogenyCategory K R) [IsIso B.toOver.hom] : Subsingleton (A ⟶ B) := by
  have := subsingleton_homGroup A B
  have h0 : ∀ t : R ⊗[ℤ] HomGroup A.toOver B.toOver, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun f g => (h0 f).trans (h0 g).symm⟩

instance (K : Type) [Field K] (R : Type) [CommRing R] (τ : K →+* K) :
    IsIso ((IsogenyCategory.twist (R := R) τ).obj (zeroAV K R)).toOver.hom := by
  change IsIso (pullback.snd (zeroAV K R).toOver.hom (Spec.map (CommRingCat.ofHom τ)))
  infer_instance

/-- The zero abelian variety has an isomorphism as structure map. -/
theorem isIso_zeroAV : IsIso (zeroAV F2bar ℚ).toOver.hom := inferInstance

/-- Any two morphisms into an object with an isomorphism as structure map agree. -/
theorem hom_eq {K : Type} [Field K] {R : Type} [CommRing R] {A B : IsogenyCategory K R}
    (hB : IsIso B.toOver.hom) (f g : A ⟶ B) : f = g :=
  (subsingleton_hom A B).elim f g

/-- The twist `(Spec 𝔽̄₂)^σ` still has an isomorphism as structure map. -/
theorem isIso_twist_zeroAV :
    IsIso ((IsogenyCategory.twist (R := ℚ) (iterateFrobenius F2bar 2 (1 : ℕ+))).obj
      (zeroAV F2bar ℚ)).toOver.hom :=
  inferInstance

/-- The zero virtual abelian variety `(Spec 𝔽̄₂, u = 0)` over `k_1 = 𝔽₂`
(`u = 1 ⊗ 0` is prime-to-`2`). -/
noncomputable def zeroVirtual : VirtualAbelianVariety.UpToIsogeny 2 1 :=
  ⟨⟨⟨zeroAV F2bar ℚ, 0⟩, ⟨0, hom_eq isIso_twist_zeroAV _ _, hom_eq isIso_zeroAV _ _⟩⟩,
    ⟨⟨0, 0, by refine hom_eq ?_ _ _; exact isIso_twist_zeroAV,
      by refine hom_eq ?_ _ _; exact isIso_zeroAV⟩, map_zero _⟩⟩

/-- If `A^∨∨` is `A` with the Poincaré bundle exchanged, the canonical map `A → A^∨∨` is the
identity. -/
theorem isBidualityHom_id {S : Scheme.{0}} {A A' : Over S} (P : (A ⊗ A').left.Modules) :
    ComplementaryLemmas.IsBidualityHom P ((Scheme.Modules.pullback (β_ A' A).hom.left).obj P) (𝟙 A) :=
  ⟨(Scheme.Modules.pullbackCongr (by rw [MonoidalCategory.whiskerLeft_id]; rfl)).app _ ≪≫
    (Scheme.Modules.pullbackId _).app _⟩

/-- **The sign of a polarization is fixed**: the negative of a polarization is not one, unless `A`
is a point. -/
theorem not_isPolarizing_neg {K : Type} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A)
    [Nontrivial A.toOver.left] {φ : A ⟶ N.dual} (hφ : ComplementaryLemmas.IsPolarizing N φ) :
    ¬ ComplementaryLemmas.IsPolarizing N (-φ) := by
  rintro ⟨q', hq', h⟩
  obtain ⟨q, hq, rfl⟩ := hφ
  have hi : Function.Injective N.homQ := by
    refine (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ)
      N.toHom.toIntLinearMap N.toHom_injective :)
  rw [← map_neg] at h
  exact NeronSeveri.Sanity.not_isPolarization_neg N hq (hi h ▸ hq')

/-- An elliptic curve `E` over an algebraically closed field of characteristic zero has a
polarization `E → E^∨`. -/
theorem exists_isPolarizing_ellipticCurve {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    ∃ (N : NeronSeveri (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W)) (φ : _ ⟶ N.dual),
      ComplementaryLemmas.IsPolarizing N φ := by
  obtain ⟨-, N, L, hL⟩ := NeronSeveri.Sanity.exists_isEffectivePolarization_ellipticCurve W
  exact ⟨N, _, _, NeronSeveri.Sanity.isPolarization_tmul_of_isEffectivePolarization N hL, rfl⟩

end AlgebraicGeometry.BObjectSanity

end
