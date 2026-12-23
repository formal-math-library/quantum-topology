import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.ClassicalLanglands.Curve.CanonicalBundle.Sanity
import Canon.ClassicalLanglands.Picard.LineBundle.Sanity
import Canon.Lemmas.AlgebraicGeometry.DifferentialsSpec
import Canon.SatakeTheory.CanonicalSquareRoot.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Etale.Kaehler

open CategoryTheory MonoidalCategory Module

namespace CategoryTheory.MonoidalCategory.SquareRoot

variable (k : Type) [Field k]

/-- `k²` is a square root of `k⁴` in `ModuleCat k`: `k² ⊗ k² ≅ k⁴`.
Catalogue: rt-def-theta-characteristic. -/
theorem nonempty_squareRoot_fin_four :
    Nonempty (SquareRoot (ModuleCat.of k (Fin 4 → k))) := by
  refine ⟨⟨ModuleCat.of k (Fin 2 → k), LinearEquiv.toModuleIso ?_⟩⟩
  exact LinearEquiv.ofFinrankEq (TensorProduct k (Fin 2 → k) (Fin 2 → k)) (Fin 4 → k)
    (by simp only [finrank_tensorProduct, finrank_fintype_fun_eq_card, Fintype.card_fin,
      Nat.reduceMul])

/-- `k²` has no square root in `ModuleCat k`: no `k`-vector space `L` has `L ⊗ L ≅ k²`.
Catalogue: rt-def-theta-characteristic. -/
theorem isEmpty_squareRoot_fin_two :
    IsEmpty (SquareRoot (ModuleCat.of k (Fin 2 → k))) := by
  refine ⟨fun θ => ?_⟩
  have h' : finrank k (TensorProduct k θ.root θ.root) = finrank k (Fin 2 → k) :=
    θ.iso.toLinearEquiv.finrank_eq
  rw [finrank_tensorProduct, finrank_fin_fun] at h'
  rcases Nat.lt_or_ge (finrank k θ.root) 2 with hn | hn
  · interval_cases (finrank k θ.root) <;>
      simp only [mul_zero, mul_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat] at h'
  · nlinarith

/-- For the square root `k²` of `k⁴`, the object `Ω^{3/2}` has dimension `8 = 2³`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem finrank_threeHalves_fin_two (θ : SquareRoot (ModuleCat.of k (Fin 4 → k)))
    (e : θ.root ≅ ModuleCat.of k (Fin 2 → k)) :
    finrank k θ.threeHalves = 8 := by
  have h2 : finrank k θ.root = 2 := by
    simpa only [finrank_fintype_fun_eq_card, Fintype.card_fin] using e.toLinearEquiv.finrank_eq
  change finrank k (TensorProduct k θ.root (TensorProduct k θ.root θ.root)) = 8
  simp only [finrank_tensorProduct, h2, Nat.reduceMul]

/-- In `Discrete (Multiplicative ℤ)`, a right dual of `X` is `X⁻¹`. -/
theorem discrete_rightDual_as {X : Discrete (Multiplicative ℤ)} [HasRightDual X] :
    (Xᘁ).as = X.as⁻¹ := by
  have h' : (1 : Multiplicative ℤ) = X.as * (Xᘁ).as := Discrete.eq_of_hom (η_ X Xᘁ)
  exact eq_inv_of_mul_eq_one_right h'.symm

/-- The object `ofAdd 1` of `Discrete (Multiplicative ℤ)` has a right dual, `ofAdd (-1)`; so the
hypotheses `[HasRightDual θ.root]` below are satisfiable.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem nonempty_hasRightDual_discrete_ofAdd_one :
    Nonempty (HasRightDual (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)))) :=
  ⟨{ rightDual := Discrete.mk (Multiplicative.ofAdd (-1 : ℤ))
     exact :=
      { evaluation' := eqToHom (by ext; rfl)
        coevaluation' := eqToHom (by ext; rfl)
        evaluation_coevaluation' := Subsingleton.elim _ _
        coevaluation_evaluation' := Subsingleton.elim _ _ } }⟩

/-- For the square root `ofAdd 1` of `ofAdd 2` in `Discrete (Multiplicative ℤ)`, the object
`Ω^{-1/2}` is `ofAdd (-1)`: neither the root `ofAdd 1` nor `K = ofAdd 2`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem nonempty_negHalf_iso_discrete
    (θ : SquareRoot (Discrete.mk (Multiplicative.ofAdd (2 : ℤ))))
    (h : θ.root = Discrete.mk (Multiplicative.ofAdd (1 : ℤ))) [HasRightDual θ.root] :
    Nonempty (θ.negHalf ≅ Discrete.mk (Multiplicative.ofAdd (-1 : ℤ))) := by
  refine ⟨Discrete.eqToIso ?_⟩
  rw [negHalf_def, discrete_rightDual_as, h]
  rfl

/-- Every square root of `ofAdd 2` in `Discrete (Multiplicative ℤ)` has `Ω^{3/2} = ofAdd 3`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem threeHalves_discrete
    (θ : SquareRoot (Discrete.mk (Multiplicative.ofAdd (2 : ℤ)))) :
    θ.threeHalves = Discrete.mk (Multiplicative.ofAdd (3 : ℤ)) := by
  have h : θ.root.as * θ.root.as = Multiplicative.ofAdd (2 : ℤ) := Discrete.eq_of_hom θ.iso.hom
  have h2 : Multiplicative.toAdd θ.root.as + Multiplicative.toAdd θ.root.as = 2 :=
    congrArg Multiplicative.toAdd h
  ext
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd θ.root.as + (Multiplicative.toAdd θ.root.as +
    Multiplicative.toAdd θ.root.as) = 3
  omega

/-- For a square root of `K = ofAdd 2` in `Discrete (Multiplicative ℤ)`,
`Ω^{-1/2} ⊗ Ω^{-1/2} ≅ Kᘁ`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem nonempty_negHalf_tensor_negHalf_iso_discrete
    (θ : SquareRoot (Discrete.mk (Multiplicative.ofAdd (2 : ℤ)))) [HasRightDual θ.root]
    [HasRightDual (Discrete.mk (Multiplicative.ofAdd (2 : ℤ)))] :
    Nonempty (θ.negHalf ⊗ θ.negHalf ≅ (Discrete.mk (Multiplicative.ofAdd (2 : ℤ)))ᘁ) := by
  have h : θ.root.as * θ.root.as = Multiplicative.ofAdd (2 : ℤ) := Discrete.eq_of_hom θ.iso.hom
  refine ⟨Discrete.eqToIso ?_⟩
  change (θ.rootᘁ).as * (θ.rootᘁ).as = _
  rw [discrete_rightDual_as, discrete_rightDual_as, ← mul_inv, h]

end CategoryTheory.MonoidalCategory.SquareRoot

namespace KaehlerDifferential

variable (k : Type) [Field k]

/-- On the affine line `𝔸¹ = Spec k[x]`, the structure sheaf itself is a theta characteristic:
`k[x] ⊗ k[x] ≅ k[x] dx = Ω[k[x]⁄k]`.
Catalogue: rt-def-theta-characteristic. -/
theorem exists_thetaCharacteristic_affineLine :
    ∃ θ : ThetaCharacteristic k (MvPolynomial Unit k),
      Nonempty (θ.root ≅ ModuleCat.of (MvPolynomial Unit k) (MvPolynomial Unit k)) := by
  let e : Ω[MvPolynomial Unit k⁄k] ≃ₗ[MvPolynomial Unit k] MvPolynomial Unit k :=
    (mvPolynomialEquiv k Unit).trans (Finsupp.uniqueLinearEquiv _ _ ())
  exact ⟨⟨𝟙_ _, λ_ _ ≪≫ e.symm.toModuleIso⟩, ⟨Iso.refl _⟩⟩

end KaehlerDifferential

namespace AlgebraicGeometry.Scheme

universe u

/-- If `Ω_{X/R} ≅ O_X` (e.g. a genus-one curve), then `O_X` is the root of a theta characteristic
of `f : X ⟶ Spec R`.
Catalogue: rt-def-theta-characteristic. -/
theorem ThetaCharacteristic.exists_root_iso_unit_of_iso_unit {X : Scheme.{u}}
    {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    (e : relativeDifferentials f ≅ SheafOfModules.unit X.ringCatSheaf) :
    ∃ θ : ThetaCharacteristic f, Nonempty (θ.root ≅ SheafOfModules.unit X.ringCatSheaf) :=
  ⟨⟨SheafOfModules.unit X.ringCatSheaf,
      (Modules.nonempty_tensorObj_unit_iso _).some ≪≫ e.symm, Modules.isInvertible_unit X⟩,
    ⟨Iso.refl _⟩⟩

/-- For a theta characteristic `Ω^{1/2}` of `f : X ⟶ Spec R`, the third tensor power of the root
is `Ω^{1/2} ⊗ Ω_{X/R}`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem ThetaCharacteristic.nonempty_tensorObj_root_iso {X : Scheme.{u}} {R : CommRingCat.{u}}
    {f : X ⟶ Spec R} (θ : ThetaCharacteristic f) :
    Nonempty (Modules.tensorObj θ.root (Modules.tensorObj θ.root θ.root) ≅
      Modules.tensorObj θ.root (relativeDifferentials f)) :=
  ⟨(PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.whiskerLeftIso
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) θ.root.val
      ((SheafOfModules.forget _).mapIso θ.iso))⟩

/-- For a theta characteristic whose root is `O_X` (so `Ω_{X/R} ≅ O_X`), the third tensor power
of the root is `O_X`.
Catalogue: rt-not-notation-1-2-3-2-chosen-square-root-1-2. -/
theorem ThetaCharacteristic.nonempty_tensorObj_root_iso_unit_of_root_iso {X : Scheme.{u}}
    {R : CommRingCat.{u}} {f : X ⟶ Spec R} (θ : ThetaCharacteristic f)
    (e : θ.root ≅ SheafOfModules.unit X.ringCatSheaf) :
    Nonempty (Modules.tensorObj θ.root (Modules.tensorObj θ.root θ.root) ≅
      SheafOfModules.unit X.ringCatSheaf) := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)
  let e' := (SheafOfModules.forget _).mapIso e
  let e₂ : Modules.tensorObj θ.root θ.root ≅ SheafOfModules.unit X.ringCatSheaf :=
    F.mapIso (MonoidalCategory.tensorIso (C := C) e' e') ≪≫
      (Modules.nonempty_tensorObj_unit_iso _).some
  exact ⟨F.mapIso (MonoidalCategory.tensorIso (C := C) e'
    ((SheafOfModules.forget _).mapIso e₂)) ≪≫ (Modules.nonempty_tensorObj_unit_iso _).some⟩

/-- On `Spec R`, the map `R → O(U)` of `Hom.constToPresheaf (𝟙 _)` is the algebra map. -/
theorem constToPresheaf_id_app (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op U) =
      CommRingCat.ofHom (algebraMap R Γ(Spec R, U)) := by
  simp only [Hom.constToPresheaf, Hom.id_appTop, Category.id_comp]
  rfl

/-- `Ω[B⁄A] = 0` for a localization `A → B` away from an element. -/
theorem subsingleton_kaehlerDifferential_of_isLocalization {A B : CommRingCat.{u}}
    (f : A ⟶ B) (r : A) (h : letI := f.hom.toAlgebra; IsLocalization.Away r B) :
    Subsingleton (CommRingCat.KaehlerDifferential f) := by
  let := f.hom.toAlgebra
  have := Algebra.FormallyUnramified.of_isLocalization (Rₘ := B) (Submonoid.powers r)
  exact Algebra.FormallyUnramified.subsingleton_kaehlerDifferential (R := A) (A := B)

/-- The zero map out of the presheaf `U ↦ Ω[O(U)⁄R]` on `Spec R` is locally injective. -/
theorem isLocallyInjective_zero_relativeDifferentials' (R : CommRingCat.{u}) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Spec R))
      (0 : (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
        (Hom.constToPresheaf (𝟙 (Spec R)))).presheaf ⟶
          (Functor.const _).obj (AddCommGrpCat.of PUnit)) := by
  constructor
  intro U x y _ pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  refine ⟨_, homOfLE hle, ?_, hr⟩
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have : Subsingleton (CommRingCat.KaehlerDifferential
      ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D))) := by
    refine subsingleton_kaehlerDifferential_of_isLocalization _ r ?_
    have e : (inferInstance : Algebra R Γ(Spec R, D)) =
        ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D)).hom.toAlgebra :=
      Algebra.algebra_ext _ _ fun a => by rw [constToPresheaf_id_app]; rfl
    exact e ▸ (inferInstance : IsLocalization.Away r Γ(Spec R, D))
  exact Subsingleton.elim (α := CommRingCat.KaehlerDifferential
      ((Hom.constToPresheaf (𝟙 (Spec R))).app (Opposite.op D))) _ _

/-- The sheaf of relative differentials of the identity of `Spec R` is zero: `Ω_{R/R} = 0`.
Catalogue: rt-def-theta-characteristic. -/
theorem isZero_relativeDifferentials_id (R : CommRingCat.{u}) :
    Limits.IsZero (relativeDifferentials (𝟙 (Spec R))) := by
  let J := Opens.grothendieckTopology (Spec R)
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Hom.constToPresheaf (𝟙 (Spec R)))
  have := isLocallyInjective_zero_relativeDifferentials' R
  let G : (TopologicalSpace.Opens (Spec R))ᵒᵖ ⥤ AddCommGrpCat.{u} :=
    (Functor.const _).obj (AddCommGrpCat.of PUnit)
  have hG : Limits.IsZero G := Functor.isZero _ fun _ =>
    show Limits.IsZero (AddCommGrpCat.of PUnit) from AddCommGrpCat.isZero_of_subsingleton _
  have : Presheaf.IsLocallySurjective J (0 : P.presheaf ⟶ G) :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun _ _ => ⟨0, rfl⟩
  have hW := J.W_of_isLocallyBijective (0 : P.presheaf ⟶ G)
  rw [GrothendieckTopology.W_iff] at hW
  have h0 : Limits.IsZero ((presheafToSheaf J AddCommGrpCat.{u}).obj P.presheaf) :=
    (Functor.map_isZero _ hG).of_iso (asIso ((presheafToSheaf J _).map 0))
  have h1 : Limits.IsZero
      ((SheafOfModules.toSheaf _).obj (relativeDifferentials (𝟙 (Spec R)))) := h0
  rw [Limits.IsZero.iff_id_eq_zero] at h1 ⊢
  exact (SheafOfModules.toSheaf _).map_injective
    (((SheafOfModules.toSheaf _).map_id _).trans
      (h1.trans ((SheafOfModules.toSheaf _).map_zero _ _).symm))

/-- Non-instance: the identity of a non-empty affine scheme has no theta characteristic, as its
sheaf of differentials is zero and the square of a line bundle is a line bundle. -/
theorem isEmpty_thetaCharacteristic_id (R : CommRingCat.{u}) [Nontrivial R] :
    IsEmpty (ThetaCharacteristic (𝟙 (Spec R))) := ⟨fun θ =>
  Modules.not_isInvertible_initial (Spec R)
    (((LineBundleSanity.isInvertible_tensorObj θ.isInvertible θ.isInvertible).of_iso θ.iso).of_iso
      ((isZero_relativeDifferentials_id R).iso
        (Limits.initialIsInitial (C := (Spec R).Modules)).isZero))⟩

/-- On `Spec A` over `Spec R` the sheaf of relative differentials is the sheaf of the module
`Ω[A⁄R]`, so its global sections are `Ω[A⁄R]`. -/
theorem relativeDifferentials_spec {R A : CommRingCat.{u}} (φ : R ⟶ A) :
    Nonempty (relativeDifferentials (Spec.map φ) ≅ tilde (CommRingCat.KaehlerDifferential φ)) ∧
      Nonempty ((moduleSpecΓFunctor (R := A)).obj (relativeDifferentials (Spec.map φ)) ≅
        CommRingCat.KaehlerDifferential φ) :=
  nonempty_relativeDifferentials_iso_tilde φ

section DualNumber

open DualNumber TrivSqZeroExt

variable (k : Type u) [Field k]

/-- The derivation `a + bε ↦ bε` of `k[ε]` over `k`. -/
noncomputable def dualNumberDerivation :
    (ModuleCat.of k[ε] k[ε]).Derivation (CommRingCat.ofHom (algebraMap k k[ε])) :=
  ModuleCat.Derivation.mk (fun x => inr x.snd)
    (fun x y => by
      ext <;> simp only [snd_add, inr_eq_smul_eps, fst_smul, fst_eps, snd_smul, snd_eps,
        smul_eq_mul, mul_zero, mul_one, fst_add, add_zero])
    (fun x y => by
      change inr (x * y).snd = x * inr y.snd + y * inr x.snd
      ext <;> simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, mul_comm, add_comm, inr_eq_smul_eps, fst_smul, fst_eps, snd_smul,
        snd_eps, zero_mul, one_mul, Algebra.mul_smul_comm, fst_add, fst_mul, snd_add, add_zero,
        MulOpposite.op_zero, zero_smul, zero_add])
    (fun a => by
      change inr (algebraMap k k[ε] a).snd = 0
      simp only [algebraMap_eq_inl, snd_inl, inr_eq_smul_eps, zero_smul])

/-- A prime of `k[ε]` consists of the elements with zero constant term. -/
theorem mem_primeSpectrum_dualNumber_iff (p : PrimeSpectrum k[ε]) (x : k[ε]) :
    x ∈ p.asIdeal ↔ x.fst = 0 := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_contra h
    have : IsUnit x := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx this)
  · have hx' : x = inr x.snd := by
      ext <;> simp only [hx, inr_eq_smul_eps, fst_smul, fst_eps, snd_smul, snd_eps, smul_eq_mul,
        mul_zero, mul_one]
    apply p.isPrime.mem_of_pow_mem 2
    rw [hx', pow_two, inr_mul_inr]
    exact p.asIdeal.zero_mem

/-- `Spec k[ε]` has a single point. -/
theorem subsingleton_primeSpectrum_dualNumber : Subsingleton (PrimeSpectrum k[ε]) :=
  ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x => by
    rw [mem_primeSpectrum_dualNumber_iff, mem_primeSpectrum_dualNumber_iff])⟩

/-- The sheaf of relative differentials of the fat point `Spec k[ε] ⟶ Spec k` is not zero.
Catalogue: rt-def-theta-characteristic. -/
theorem not_isZero_relativeDifferentials_dualNumber :
    ¬ Limits.IsZero (relativeDifferentials
      (Spec.map (CommRingCat.ofHom (algebraMap k k[ε])))) := by
  intro h
  have := subsingleton_primeSpectrum_dualNumber k
  let f := Spec.map (CommRingCat.ofHom (algebraMap k k[ε]))
  let J := Opens.grothendieckTopology (Spec (CommRingCat.of k[ε]))
  let P := PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf
  have h1 : Limits.IsZero ((presheafToSheaf J AddCommGrpCat.{u}).obj P.presheaf) :=
    (SheafOfModules.toSheaf _).map_isZero h
  have h2 : Limits.IsZero
      (((presheafToSheaf J AddCommGrpCat.{u}).obj P.presheaf).obj.obj (Opposite.op ⊤)) :=
    (sheafToPresheaf J _ ⋙ (CategoryTheory.evaluation _ _).obj (Opposite.op ⊤)).map_isZero h1
  have := AddCommGrpCat.subsingleton_of_isZero h2
  let s : Γ(Spec (CommRingCat.of k[ε]), ⊤) := (ΓSpecIso (CommRingCat.of k[ε])).inv ε
  let ds : ToType (P.presheaf.obj (Opposite.op ⊤)) := CommRingCat.KaehlerDifferential.d
    (f := f.constToPresheaf.app (Opposite.op ⊤)) s
  have h3 := Presheaf.equalizerSieve_mem J (toSheafify J P.presheaf) ds 0
    (Subsingleton.elim _ _)
  let pt : Spec (CommRingCat.of k[ε]) := (inferInstance : Nonempty (PrimeSpectrum k[ε])).some
  obtain ⟨V, g, hg, hpt⟩ := h3 pt trivial
  obtain rfl : V = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    exact (Subsingleton.elim (α := PrimeSpectrum k[ε]) x pt) ▸ hpt
  obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
  have hds : ds = 0 := by
    simpa only [Presheaf.equalizerSieve, op_id, CategoryTheory.Functor.map_id, map_zero,
      ConcreteCategory.id_apply] using hg
  have fac : 𝟙 (CommRingCat.of k) ≫ CommRingCat.ofHom (algebraMap k k[ε]) =
      f.constToPresheaf.app (Opposite.op ⊤) ≫ (ΓSpecIso (CommRingCat.of k[ε])).hom := by
    simp only [Category.id_comp, Functor.const_obj_obj, Hom.constToPresheaf, homOfLE_leOfHom,
      homOfLE_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      ΓSpecIso_naturality, Iso.inv_hom_id_assoc, f]
  have key := congrArg (fun x => (dualNumberDerivation k).desc
    (CommRingCat.KaehlerDifferential.map fac x)) hds
  rw [CommRingCat.KaehlerDifferential.map_d] at key
  erw [ModuleCat.Derivation.desc_d, map_zero] at key
  rw [CategoryTheory.Iso.inv_hom_id_apply] at key
  change (inr (ε : k[ε]).snd : k[ε]) = 0 at key
  simpa only [snd_eps, inr_eq_smul_eps, one_smul, snd_zero, one_ne_zero] using congrArg snd key

end DualNumber

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.ThetaCharacteristicSanity

universe u

section General

variable {O : Type u} [CommRing O] {Ω : ModuleCat.{u} O}

/-- `Ω^{3/2}` of a square root in the category of `O`-modules is the object `Ω^{3/2}` of the
square root in a monoidal category. -/
theorem threeHalves_eq (θ : SquareRoot Ω) :
    ThetaCharacteristic.threeHalves θ = θ.threeHalves :=
  rfl

/-- `Ω^{3/2} ≅ Ω^{1/2} ⊗ Ω`, by the chosen isomorphism `Ω^{1/2} ⊗ Ω^{1/2} ≅ Ω`. -/
theorem nonempty_threeHalves_iso (θ : SquareRoot Ω) :
    Nonempty (ThetaCharacteristic.threeHalves θ ≅ θ.root ⊗ Ω) :=
  ⟨whiskerLeftIso θ.root θ.iso⟩

/-- A square root of an invertible module is invertible: for invertible `Ω` the square roots in
the category of all modules are the square roots among invertible modules. -/
theorem invertible_root (θ : SquareRoot Ω) [Module.Invertible O Ω] :
    Module.Invertible O θ.root :=
  Module.Invertible.left (N := TensorProduct O θ.root (Module.Dual O Ω))
    ((TensorProduct.assoc O θ.root θ.root (Module.Dual O Ω)).symm ≪≫ₗ
      TensorProduct.congr θ.iso.toLinearEquiv (LinearEquiv.refl O _) ≪≫ₗ
      TensorProduct.comm O Ω (Module.Dual O Ω) ≪≫ₗ Module.Invertible.linearEquiv O Ω)

/-- For invertible `Ω`, the root of a square root in the category of all modules is an invertible
module, and so is `Ω^{3/2}`: these are the square roots among invertible modules and their third
tensor powers. -/
theorem invertible_root_and_threeHalves (θ : SquareRoot Ω) [Module.Invertible O Ω] :
    Module.Invertible O θ.root ∧ Module.Invertible O (ThetaCharacteristic.threeHalves θ) := by
  have := invertible_root θ
  exact ⟨this,
    inferInstanceAs (Module.Invertible O (TensorProduct O θ.root (TensorProduct O θ.root θ.root)))⟩

end General

section Rank

variable (k : Type) [Field k]

/-- For every square root of `k⁴` over a field `k` (its root has dimension `2`), the module
`Ω^{3/2}` has dimension `8 = 2³`: not `4` (the square), `2` (the root) or `64` (the cube of
`Ω`). -/
theorem finrank_threeHalves_fin_four (θ : SquareRoot (ModuleCat.of k (Fin 4 → k))) :
    finrank k (ThetaCharacteristic.threeHalves θ) = 8 := by
  have h' : finrank k (TensorProduct k θ.root θ.root) = finrank k (Fin 4 → k) :=
    θ.iso.toLinearEquiv.finrank_eq
  rw [finrank_tensorProduct, finrank_fin_fun] at h'
  have h2 : finrank k θ.root = 2 := by
    rcases Nat.lt_or_ge (finrank k θ.root) 3 with hn | hn
    · interval_cases (finrank k θ.root) <;> omega
    · nlinarith
  change finrank k (TensorProduct k θ.root (TensorProduct k θ.root θ.root)) = 8
  simp only [finrank_tensorProduct, h2, Nat.reduceMul]

end Rank

section Sign

variable {O : Type u} [CommRing O] {Ω Ω' : ModuleCat.{u} O}

/-- The exponent `3` is odd: a morphism `φ` between the roots of two square roots and its negative
`-φ` induce opposite morphisms between the modules `Ω^{3/2}`. -/
theorem tensorHom_neg_threeHalves (θ : SquareRoot Ω) (θ' : SquareRoot Ω')
    (φ : θ.root ⟶ θ'.root) :
    @Eq (ThetaCharacteristic.threeHalves θ ⟶ ThetaCharacteristic.threeHalves θ')
      (MonoidalCategory.tensorHom (-φ) (MonoidalCategory.tensorHom (-φ) (-φ)))
      (-MonoidalCategory.tensorHom φ (MonoidalCategory.tensorHom φ φ)) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext_threefold'
  intro x y z
  have hneg : ∀ w : θ.root, (ConcreteCategory.hom (-φ)) w = -(ConcreteCategory.hom φ) w :=
    fun w => rfl
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  simp only [hneg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- The automorphism `-1` of the root of a square root is compatible with the isomorphism to `Ω`,
and it acts on `Ω^{3/2}` by `-1`: two choices of the square root identify their modules `Ω^{3/2}`
only up to sign. -/
theorem neg_id_threeHalves (θ : SquareRoot Ω) :
    MonoidalCategory.tensorHom (-𝟙 θ.root) (-𝟙 θ.root) ≫ θ.iso.hom = θ.iso.hom ∧
      MonoidalCategory.tensorHom (-𝟙 θ.root)
          (MonoidalCategory.tensorHom (-𝟙 θ.root) (-𝟙 θ.root)) =
        -𝟙 (ThetaCharacteristic.threeHalves θ) := by
  constructor
  · have h : MonoidalCategory.tensorHom (-𝟙 θ.root) (-𝟙 θ.root) = 𝟙 (θ.root ⊗ θ.root) := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      have hneg : ∀ w : θ.root, (ConcreteCategory.hom (-𝟙 θ.root)) w = -w := fun w => rfl
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
      simp only [hneg, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
      rfl
    rw [h, Category.id_comp]
  · rw [tensorHom_neg_threeHalves θ θ (𝟙 θ.root)]
    congr 1
    simp only [MonoidalCategory.id_tensorHom_id]
    rfl

end Sign

section FormalDisc

open PowerSeries KaehlerDifferential

/-- The canonical module of a local algebra `O` over a field `k`: the module of Kähler
differentials of `O` over `k`, made separated for the topology of the maximal ideal (the
completed module of differentials). -/
abbrev canonicalModule (k O : Type) [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] : Type :=
  Ω[O⁄k] ⧸ (⨅ n : ℕ, (IsLocalRing.maximalIdeal O ^ n) • (⊤ : Submodule O Ω[O⁄k]))

variable (k : Type) [Field k]

/-- The `k⟦X⟧`-linear map `Ω[k⟦X⟧⁄k] → k⟦X⟧` induced by the derivation `d/dX`. -/
noncomputable abbrev ddX : Ω[k⟦X⟧⁄k] →ₗ[k⟦X⟧] k⟦X⟧ :=
  (PowerSeries.derivative k).liftKaehlerDifferential

theorem ddX_D (g : k⟦X⟧) : ddX k (D k k⟦X⟧ g) = PowerSeries.derivative k g :=
  Derivation.liftKaehlerDifferential_comp_D _ g

/-- `dg - g' dX` is divisible by `Xⁿ`, for every `n`. -/
theorem exists_D_sub_eq_pow_smul (n : ℕ) : ∀ g : k⟦X⟧, ∃ y : Ω[k⟦X⟧⁄k],
    D k k⟦X⟧ g - PowerSeries.derivative k g • D k k⟦X⟧ X = (X : k⟦X⟧) ^ n • y := by
  induction n with
  | zero => intro g; exact ⟨_, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    intro g
    obtain ⟨y, hy⟩ := ih (PowerSeries.mk fun p => coeff (p + 1) g)
    refine ⟨y, ?_⟩
    set h : k⟦X⟧ := PowerSeries.mk fun p => coeff (p + 1) g with hh
    have hg : g = X * h + C (constantCoeff g) := eq_X_mul_shift_add_const g
    have hC : D k k⟦X⟧ (C (constantCoeff g)) = 0 := by
      have : (C (constantCoeff g) : k⟦X⟧) = algebraMap k k⟦X⟧ (constantCoeff g) := rfl
      rw [this, Derivation.map_algebraMap]
    have h1 : D k k⟦X⟧ g = (X : k⟦X⟧) • D k k⟦X⟧ h + h • D k k⟦X⟧ X := by
      conv_lhs => rw [hg]
      rw [map_add, hC, add_zero, Derivation.leibniz]
    have h2 : PowerSeries.derivative k g = X * PowerSeries.derivative k h + h := by
      conv_lhs => rw [hg]
      rw [map_add, derivative_C, add_zero, Derivation.leibniz, derivative_X]
      simp [smul_eq_mul]
    rw [h1, h2, add_smul, mul_smul, pow_succ, mul_smul, smul_comm ((X : k⟦X⟧) ^ n) X y, ← hy,
      smul_sub]
    abel

theorem mem_pow_smul_top_iff (n : ℕ) (ω : Ω[k⟦X⟧⁄k]) :
    ω ∈ (IsLocalRing.maximalIdeal k⟦X⟧ ^ n) • (⊤ : Submodule k⟦X⟧ Ω[k⟦X⟧⁄k]) ↔
      ∃ y, ω = (X : k⟦X⟧) ^ n • y := by
  rw [maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, rfl⟩

theorem exists_sub_eq_pow_smul (n : ℕ) (ω : Ω[k⟦X⟧⁄k]) :
    ∃ y, ω - ddX k ω • D k k⟦X⟧ X = (X : k⟦X⟧) ^ n • y := by
  have hω : ω ∈ Submodule.span k⟦X⟧ (Set.range (D k k⟦X⟧)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [ddX_D]
    exact exists_D_sub_eq_pow_smul k n g
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, add_smul, smul_add, ← ha, ← hb]
    abel
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨c • a, ?_⟩
    rw [map_smul, smul_eq_mul, mul_smul, smul_comm ((X : k⟦X⟧) ^ n) c a, ← ha, smul_sub]

/-- The kernel of `d/dX` on differentials is the submodule of elements divisible by every power
of the maximal ideal. -/
theorem ker_ddX : LinearMap.ker (ddX k) =
    ⨅ n : ℕ, (IsLocalRing.maximalIdeal k⟦X⟧ ^ n) • (⊤ : Submodule k⟦X⟧ Ω[k⟦X⟧⁄k]) := by
  ext ω
  simp only [LinearMap.mem_ker, Submodule.mem_iInf, mem_pow_smul_top_iff]
  constructor
  · intro h n
    obtain ⟨y, hy⟩ := exists_sub_eq_pow_smul k n ω
    rw [h, zero_smul, sub_zero] at hy
    exact ⟨y, hy⟩
  · intro h
    ext n
    obtain ⟨y, hy⟩ := h (n + 1)
    rw [hy, map_smul, smul_eq_mul, map_zero]
    have : (X : k⟦X⟧) ^ (n + 1) ∣ X ^ (n + 1) * ddX k y := dvd_mul_right _ _
    exact (X_pow_dvd_iff.mp this) n (Nat.lt_succ_self n)

theorem ddX_surjective : Function.Surjective (ddX k) := fun g =>
  ⟨g • D k k⟦X⟧ X, by rw [map_smul, ddX_D, derivative_X, smul_eq_mul, mul_one]⟩

/-- On the formal disc `Spec k⟦X⟧` the canonical module is free of rank one: the derivation
`d/dX` identifies it with `k⟦X⟧`. -/
noncomputable def canonicalEquiv : canonicalModule k k⟦X⟧ ≃ₗ[k⟦X⟧] k⟦X⟧ :=
  (Submodule.quotEquivOfEq _ _ (ker_ddX k).symm).trans
    ((ddX k).quotKerEquivOfSurjective (ddX_surjective k))

/-- The identification of the canonical module of the disc with `k⟦X⟧` sends the class of the
differential `dg` to the derivative `g'`; in particular the class of `dX` is a basis. -/
theorem canonicalEquiv_mk_D (g : k⟦X⟧) :
    canonicalEquiv k (Submodule.Quotient.mk (D k k⟦X⟧ g)) = PowerSeries.derivative k g := by
  simp [canonicalEquiv]

/-- The standard square root of the canonical module of the disc: the module `k⟦X⟧`, with
`f ⊗ g ↦ f g dX`. -/
noncomputable def discSquareRoot : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧)) where
  root := 𝟙_ (ModuleCat k⟦X⟧)
  iso := λ_ (𝟙_ (ModuleCat k⟦X⟧)) ≪≫ (canonicalEquiv k).symm.toModuleIso

/-- The canonical module of the disc is invertible (a line bundle). -/
theorem invertible_canonicalModule : Module.Invertible k⟦X⟧ (canonicalModule k k⟦X⟧) :=
  .congr (canonicalEquiv k).symm

/-- For the standard square root of the canonical module of the disc, `Ω^{3/2}` is free of rank
one. -/
theorem nonempty_threeHalves_discSquareRoot_iso :
    Nonempty (ThetaCharacteristic.threeHalves (discSquareRoot k) ≅ 𝟙_ (ModuleCat k⟦X⟧)) :=
  ⟨whiskerLeftIso _ (λ_ _) ≪≫ λ_ _⟩

/-- On the disc every square root of the canonical module has a free root of rank one. -/
theorem nonempty_root_iso_unit (θ : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧))) :
    Nonempty (θ.root ≅ 𝟙_ (ModuleCat k⟦X⟧)) := by
  have := invertible_canonicalModule k
  have := invertible_root θ
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free k⟦X⟧ θ.root)
  exact ⟨e.toModuleIso⟩

/-- On the disc the square root of the canonical module is unique up to isomorphism, and with it
the module `Ω^{3/2}`. -/
theorem nonempty_root_iso_and_threeHalves_iso
    (θ θ' : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧))) :
    Nonempty (θ.root ≅ θ'.root) ∧
      Nonempty (ThetaCharacteristic.threeHalves θ ≅ ThetaCharacteristic.threeHalves θ') := by
  obtain ⟨e⟩ := nonempty_root_iso_unit k θ
  obtain ⟨e'⟩ := nonempty_root_iso_unit k θ'
  exact ⟨⟨e ≪≫ e'.symm⟩, ⟨MonoidalCategory.tensorIso (e ≪≫ e'.symm)
    (MonoidalCategory.tensorIso (e ≪≫ e'.symm) (e ≪≫ e'.symm))⟩⟩

/-- On the disc `Ω^{3/2}` is free of rank one, for every square root of the canonical module. -/
theorem nonempty_threeHalves_iso_unit
    (θ : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧))) :
    Nonempty (ThetaCharacteristic.threeHalves θ ≅ 𝟙_ (ModuleCat k⟦X⟧)) := by
  obtain ⟨e⟩ := nonempty_root_iso_unit k θ
  exact ⟨MonoidalCategory.tensorIso e (MonoidalCategory.tensorIso e e) ≪≫
    whiskerLeftIso _ (λ_ _) ≪≫ λ_ _⟩

/-- On the disc an automorphism of a square root that is compatible with the isomorphism to the
canonical module is `1` or `-1`. -/
theorem aut_eq_id_or_eq_neg_id (θ : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧)))
    (e : θ.root ≅ θ.root)
    (h : MonoidalCategory.tensorHom e.hom e.hom ≫ θ.iso.hom = θ.iso.hom) :
    e.hom = 𝟙 _ ∨ e.hom = -𝟙 _ := by
  have := invertible_canonicalModule k
  have := invertible_root θ
  obtain ⟨u, hu⟩ := (Module.Invertible.toModuleEnd_bijective (R := k⟦X⟧) (M := θ.root)).2 e.hom.hom
  have h1 : MonoidalCategory.tensorHom e.hom e.hom = 𝟙 _ := by
    rw [← cancel_mono θ.iso.hom, h, Category.id_comp]
  have h2 : Module.toModuleEnd k⟦X⟧ (S := k⟦X⟧) (TensorProduct k⟦X⟧ θ.root θ.root) (u * u) =
      Module.toModuleEnd k⟦X⟧ (S := k⟦X⟧) (TensorProduct k⟦X⟧ θ.root θ.root) 1 := by
    apply TensorProduct.ext'
    intro x y
    have h3 : e.hom.hom x ⊗ₜ[k⟦X⟧] e.hom.hom y = x ⊗ₜ[k⟦X⟧] y :=
      congrArg (fun f => f.hom (x ⊗ₜ[k⟦X⟧] y)) h1
    rw [← hu] at h3
    change (u * u) • (x ⊗ₜ[k⟦X⟧] y) = (1 : k⟦X⟧) • (x ⊗ₜ[k⟦X⟧] y)
    rw [one_smul, mul_smul]
    refine Eq.trans ?_ h3
    change u • u • (x ⊗ₜ[k⟦X⟧] y) = (u • x) ⊗ₜ[k⟦X⟧] (u • y)
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have h4 : u * u = 1 :=
    (Module.Invertible.toModuleEnd_bijective (R := k⟦X⟧)
      (M := TensorProduct k⟦X⟧ θ.root θ.root)).1 h2
  have h5 : (u - 1) * (u + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · left
    apply ModuleCat.hom_ext
    rw [← hu, sub_eq_zero.mp h6, map_one]
    rfl
  · right
    apply ModuleCat.hom_ext
    rw [← hu, eq_neg_of_add_eq_zero_left h6, map_neg, map_one]
    rfl

/-- On the disc an automorphism of a square root that is compatible with the isomorphism to the
canonical module is `1` or `-1`, and it acts on `Ω^{3/2}` by the same sign: the module `Ω^{3/2}`
of the disc is determined up to an isomorphism that is unique up to sign. -/
theorem aut_threeHalves_eq_id_or_eq_neg_id
    (θ : SquareRoot (ModuleCat.of k⟦X⟧ (canonicalModule k k⟦X⟧))) (e : θ.root ≅ θ.root)
    (h : MonoidalCategory.tensorHom e.hom e.hom ≫ θ.iso.hom = θ.iso.hom) :
    (e.hom = 𝟙 _ ∧
        MonoidalCategory.tensorHom e.hom (MonoidalCategory.tensorHom e.hom e.hom) =
          𝟙 (ThetaCharacteristic.threeHalves θ)) ∨
      (e.hom = -𝟙 _ ∧
        MonoidalCategory.tensorHom e.hom (MonoidalCategory.tensorHom e.hom e.hom) =
          -𝟙 (ThetaCharacteristic.threeHalves θ)) := by
  rcases aut_eq_id_or_eq_neg_id k θ e h with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    rw [h1]
    simp only [MonoidalCategory.id_tensorHom_id]
    rfl
  · refine Or.inr ⟨h1, ?_⟩
    rw [h1]
    exact (neg_id_threeHalves θ).2

end FormalDisc

/-! ### Smooth projective curves -/

section Curve

universe w w'

open Modules ClassicalLanglands SatakeTheory

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- On a smooth curve over a field the sheaf of relative differentials is the canonical bundle, and
so a line bundle. -/
theorem isInvertible_relativeDifferentials [SmoothOfRelativeDimension 1 f] :
    Nonempty (relativeDifferentials f ≅ canonicalBundle f) ∧
      (relativeDifferentials f).IsInvertible :=
  have e := DifferentialsComparison.relativeDifferentialsIso f
  ⟨⟨e⟩, (isLocallyFreeOfRank_one_iff.1
    (CanonicalBundleSanity.isLocallyFreeOfRank_one_canonicalBundle f)).of_iso e.symm⟩

variable [IsAlgClosed k] [CharZero k]

section Genus

variable [IsSmoothProjectiveCurve f] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- A smooth projective curve of genus `g` has `g` independent global differentials, and the sheaf
of relative differentials has degree `2g - 2`. -/
theorem finrank_and_hasLineDegree_relativeDifferentials :
    finrank k (cohomologyModule f (relativeDifferentials f) 0) =
        finrank k (cohomologyModule f (structureModule X) 1) ∧
      (relativeDifferentials f).HasLineDegree f
        (2 * finrank k (cohomologyModule f (structureModule X) 1) - 2) :=
  have e := DifferentialsComparison.relativeDifferentialsIso f
  ⟨((cohomologyFunctor f 0).mapIso e).toLinearEquiv.finrank_eq.trans
      (CanonicalBundleSanity.finrank_cohomology_zero f),
    (CanonicalBundleSanity.hasLineDegree f).of_iso e.symm⟩

/-- A theta characteristic of a smooth projective curve of genus `g` has degree `g - 1`. -/
theorem hasLineDegree_root (θ : ThetaCharacteristic f) :
    θ.root.HasLineDegree f (finrank k (cohomologyModule f (structureModule X) 1) - 1) := by
  obtain ⟨e, he⟩ := CanonicalSquareRootTests.exists_equiv_thetaCharacteristic (f := f)
  have h := CanonicalSquareRootTests.hasLineDegree f (e.symm θ)
  rwa [← he, e.apply_symm_apply] at h

/-- A smooth projective curve of genus `g` has `2 ^ (2g)` theta characteristics up to isomorphism. -/
theorem exists_thetaCharacteristics :
    ∃ θ : Fin (2 ^ (2 * finrank k (cohomologyModule f (structureModule X) 1))) →
        ThetaCharacteristic f,
      (∀ i j, Nonempty ((θ i).root ≅ (θ j).root) → i = j) ∧
        ∀ θ' : ThetaCharacteristic f, ∃ i, Nonempty (θ'.root ≅ (θ i).root) := by
  obtain ⟨e, he⟩ := CanonicalSquareRootTests.exists_equiv_thetaCharacteristic (f := f)
  obtain ⟨r, hr, hs⟩ := CanonicalSquareRootTests.exists_canonicalSquareRoots f
  refine ⟨fun i => e (r i), fun i j h => hr i j (by rwa [he, he] at h), fun θ' => ?_⟩
  obtain ⟨i, a, -⟩ := hs (e.symm θ')
  exact ⟨i, by rw [he, ← e.apply_symm_apply θ', he]; exact ⟨a⟩⟩

end Genus

section ProjectiveLine

variable (k)

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

/-- The sheaf of relative differentials of the projective line is `𝒪(-2)`: it has degree `-2`, and
no global section but zero. -/
theorem relativeDifferentials_projectiveLine :
    Nonempty (relativeDifferentials (projectiveLine k).hom ≅
        dual ((projectiveSpaceChartData 1 k).twist 2)) ∧
      (relativeDifferentials (projectiveLine k).hom).HasLineDegree (projectiveLine k).hom (-2) ∧
      Subsingleton Γ(relativeDifferentials (projectiveLine k).hom, ⊤) :=
  have e := DifferentialsComparison.relativeDifferentialsIso (projectiveLine k).hom
  have ⟨t⟩ := CanonicalBundleSanity.nonempty_projectiveLine_iso k
  ⟨⟨e ≪≫ t⟩, (CanonicalBundleSanity.hasLineDegree_projectiveLine k).of_iso e.symm,
    @Function.Injective.subsingleton _ _ _ (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
      (CanonicalBundleSanity.subsingleton_projectiveLine_sections k)⟩

/-- The projective line has one theta characteristic up to isomorphism. It has degree `-1`, and is
not the structure sheaf. -/
theorem exists_thetaCharacteristic_projectiveLine :
    ∃ θ : ThetaCharacteristic (projectiveLine k).hom,
      θ.root.HasLineDegree (projectiveLine k).hom (-1) ∧
        IsEmpty (θ.root ≅ structureModule (projectiveLine k).left) ∧
        ∀ θ' : ThetaCharacteristic (projectiveLine k).hom, Nonempty (θ'.root ≅ θ.root) := by
  obtain ⟨e, he⟩ := CanonicalSquareRootTests.exists_equiv_thetaCharacteristic
    (f := (projectiveLine k).hom)
  obtain ⟨r⟩ := CanonicalSquareRootTests.nonempty_projectiveLine k
  refine ⟨e r, he r ▸ CanonicalSquareRootTests.hasLineDegree_projectiveLine r,
    he r ▸ CanonicalSquareRootTests.isEmpty_iso_structureModule r, fun θ' => ?_⟩
  obtain ⟨a, -⟩ := CanonicalSquareRootTests.exists_iso_projectiveLine (e.symm θ') r
  rw [he, ← e.apply_symm_apply θ', he]
  exact ⟨a⟩

end ProjectiveLine

end Curve

end AlgebraicGeometry.Scheme.ThetaCharacteristicSanity

namespace CategoryTheory

/-- In a `ℤ`-graded setting, the dualizing object `ω[1]` has in degree `-1` the degree-`0` part
of `ω`: the shift is by `+1`, i.e. `(ω[1])ⁿ = ωⁿ⁺¹`.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem curveDualizingObject_apply_neg_one {C : Type*} [Category C]
    (ω : GradedObjectWithShift (1 : ℤ) C) :
    curveDualizingObject ω (-1) = ω 0 := by
  simp only [Int.reduceNeg, curveDualizingObject_def, GradedObject.shiftFunctor_obj_apply,
    Int.zsmul_eq_mul, mul_one, neg_add_cancel]

/-- For `ω` concentrated in degree `0`, the dualizing object `ω[1]` vanishes in degree `0`, so it
differs from `ω`.
Catalogue: rt-not-convention-x-versus-dualizing-sheaf. -/
theorem isEmpty_curveDualizingObject_zero :
    IsEmpty (curveDualizingObject
      (show GradedObjectWithShift (1 : ℤ) Type from fun n => if n = 0 then Unit else Empty) 0) := by
  simp only [curveDualizingObject_def, GradedObject.shiftFunctor_obj_apply, Int.zsmul_eq_mul,
    mul_one, zero_add, one_ne_zero, ↓reduceIte]
  exact inferInstanceAs (IsEmpty Empty)

end CategoryTheory

open CategoryTheory Polynomial

namespace RT.Witnesses.AlgebraicGeometry.Curve.ThetaCharacteristic

universe u

/-- For a localization `k[X] → B`, the map `b ↦ b • dX` from `B` to `Ω[B⁄k]` is bijective. -/
theorem bijective_smul_d_of_isLocalization {k : Type u} [Field k] {B : CommRingCat.{u}}
    (φ : CommRingCat.of k ⟶ B) (ψ : CommRingCat.of k[X] ⟶ B)
    (fac : CommRingCat.ofHom (algebraMap k k[X]) ≫ ψ = φ) (g : k[X])
    (h : letI := ψ.hom.toAlgebra; IsLocalization.Away g B) :
    Function.Bijective (fun b : B => (b • CommRingCat.KaehlerDifferential.d (f := φ) (ψ X) :
      CommRingCat.KaehlerDifferential φ)) := by
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom fac).symm
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) (Submonoid.powers g)
  let e₁ : B ≃ₗ[k[X]] TensorProduct k[X] B Ω[k[X]⁄k] :=
    (TensorProduct.rid k[X] B).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl _ _) (KaehlerDifferential.polynomialEquiv k).symm
  let e₂ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] B
  have : (fun b : B => (b • CommRingCat.KaehlerDifferential.d (f := φ) (ψ X) :
      CommRingCat.KaehlerDifferential φ)) = e₂ ∘ e₁ := by
    ext b
    simp [e₁, e₂, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply]
    rfl
  rw [this]
  exact e₂.bijective.comp e₁.bijective

open _root_.AlgebraicGeometry TopologicalSpace

/-- A morphism of presheaves of abelian groups on `Spec R` that is bijective on every basic open
is locally injective. -/
theorem isLocallyInjective_of_bijective_basicOpen {R : CommRingCat.{u}}
    {F G : (Spec R).Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : F ⟶ G)
    (h : ∀ r : R, Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen r)))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (Spec R)) φ := by
  constructor
  intro U x y hxy pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  refine ⟨_, homOfLE hle, ?_, hr⟩
  apply (h r).1
  erw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]

/-- A morphism of presheaves of abelian groups on `Spec R` that is bijective on every basic open
is locally surjective. -/
theorem isLocallySurjective_of_bijective_basicOpen {R : CommRingCat.{u}}
    {F G : (Spec R).Opensᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : F ⟶ G)
    (h : ∀ r : R, Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen r)))) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (Spec R)) φ := by
  constructor
  intro U s pt hpt
  obtain ⟨_, ⟨r, rfl⟩, hr, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
  exact ⟨_, homOfLE hle, (h r).2 _, hr⟩

/-- The restriction map `R ≅ O(Spec R) ⟶ O(U)`. -/
noncomputable abbrev toSec (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    R ⟶ (Spec R).presheaf.obj (Opposite.op U) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op

/-- `O(D(r))` is the localization of `R` away from `r`, for the algebra structure `toSec`. -/
theorem isLocalization_toSec (R : CommRingCat.{u}) (r : R) :
    letI := (toSec R (PrimeSpectrum.basicOpen r)).hom.toAlgebra
    IsLocalization.Away r ((Spec R).presheaf.obj (Opposite.op (PrimeSpectrum.basicOpen r))) := by
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have e : (inferInstance : Algebra R Γ(Spec R, D)) = (toSec R D).hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun a => rfl
  exact e ▸ (inferInstance : IsLocalization.Away r Γ(Spec R, D))

variable (k : Type u) [Field k]

/-- The affine line `𝔸¹ = Spec k[X] ⟶ Spec k`. -/
noncomputable abbrev affineLine : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

/-- The ring of sections `O_{𝔸¹}(U)`. -/
noncomputable abbrev sec (U : (Spec (CommRingCat.of k[X])).Opens) : CommRingCat.{u} :=
  (Spec (CommRingCat.of k[X])).presheaf.obj (Opposite.op U)

/-- The coordinate `X` as a section of `O_{𝔸¹}` over `U`. -/
noncomputable def coord (U : (Spec (CommRingCat.of k[X])).Opens) :
    sec k U :=
  toSec (CommRingCat.of k[X]) U X

/-- The coordinate sections are compatible with restriction. -/
theorem presheaf_map_coord {U V : (Spec (CommRingCat.of k[X])).Opens} (i : U ⟶ V) :
    (Spec (CommRingCat.of k[X])).presheaf.map i.op (coord k V) = coord k U := by
  simp only [coord]
  rw [← ConcreteCategory.comp_apply]
  simp only [toSec, Category.assoc, ← Functor.map_comp]
  rfl

/-- The presheaf `U ↦ Ω[O(U)⁄k]` on `𝔸¹`. -/
noncomputable abbrev differentialsPresheaf :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Scheme.Hom.constToPresheaf (affineLine k))

/-- The section `dX` of `U ↦ Ω[O(U)⁄k]`. -/
noncomputable def dX : (differentialsPresheaf k).sections :=
  (differentialsPresheaf k).sectionsMk
    (fun U => (PresheafOfModules.DifferentialsConstruction.derivation'
      (Scheme.Hom.constToPresheaf (affineLine k))).d (coord k U.unop))
    (fun U V i => by
      rw [← PresheafOfModules.Derivation.d_map]
      exact congrArg _ (presheaf_map_coord k i.unop))

/-- The map `O_{𝔸¹} ⟶ Ω`, `1 ↦ dX`, of presheaves of modules. -/
noncomputable def unitToDifferentials :
    PresheafOfModules.unit _ ⟶ differentialsPresheaf k :=
  (differentialsPresheaf k).unitHomEquiv.symm (dX k)

/-- The basic open `D(g) ⊆ 𝔸¹`. -/
noncomputable abbrev basicOpen (g : k[X]) : (Spec (CommRingCat.of k[X])).Opens :=
  PrimeSpectrum.basicOpen (R := CommRingCat.of k[X]) g

/-- On a basic open, the map `O(D(g)) → Ω[O(D(g))⁄k]`, `b ↦ b • dX`, is bijective. -/
theorem bijective_unitToDifferentials_basicOpen (g : k[X]) :
    Function.Bijective (((PresheafOfModules.toPresheaf _).map (unitToDifferentials k)).app
      (Opposite.op (basicOpen k g))) := by
  have fac : CommRingCat.ofHom (algebraMap k k[X]) ≫ toSec (CommRingCat.of k[X]) (basicOpen k g) =
      (Scheme.Hom.constToPresheaf (affineLine k)).app (Opposite.op (basicOpen k g)) := by
    simp only [toSec, Scheme.Hom.constToPresheaf]
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hloc := isLocalization_toSec (CommRingCat.of k[X]) g
  have key := bijective_smul_d_of_isLocalization _ _ fac g hloc
  exact key

/-- `1 ↦ dX` becomes an isomorphism `O_{𝔸¹} ≅ Ω_{𝔸¹/k}` after sheafification. -/
theorem isIso_sheafification_map_unitToDifferentials :
    IsIso ((PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).map (unitToDifferentials k)) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
  let φ := (PresheafOfModules.toPresheaf _).map (unitToDifferentials k)
  have hb : ∀ g : CommRingCat.of k[X],
      Function.Bijective (φ.app (Opposite.op (PrimeSpectrum.basicOpen g))) :=
    bijective_unitToDifferentials_basicOpen k
  have := isLocallyInjective_of_bijective_basicOpen φ hb
  have := isLocallySurjective_of_bijective_basicOpen φ hb
  have hW := (Opens.grothendieckTopology (Spec (CommRingCat.of k[X]))).W_of_isLocallyBijective φ
  rw [GrothendieckTopology.W_iff] at hW
  exact hW

/-- The sheaf of relative differentials of `𝔸¹ ⟶ Spec k` is free on `dX`: `Ω_{𝔸¹/k} ≅ O_{𝔸¹}`. -/
noncomputable def relativeDifferentialsIsoUnit :
    Scheme.relativeDifferentials (affineLine k) ≅
      SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf :=
  have := isIso_sheafification_map_unitToDifferentials k
  (asIso ((PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).map (unitToDifferentials k))).symm ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf)

/-- The structure sheaf of the affine line `𝔸¹ = Spec k[X] ⟶ Spec k` is a theta characteristic:
`O_{𝔸¹} ⊗ O_{𝔸¹} ≅ O_{𝔸¹} ≅ Ω_{𝔸¹/k}`, the last isomorphism sending `1` to `dX`. -/
noncomputable def affineLineThetaCharacteristic : Scheme.ThetaCharacteristic (affineLine k) where
  root := SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf
  iso := (PresheafOfModules.sheafification
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor (C := PresheafOfModules.{u}
        ((Spec (CommRingCat.of k[X])).presheaf ⋙ forget₂ _ _))
        (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf).val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (Spec (CommRingCat.of k[X])).ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit (Spec (CommRingCat.of k[X])).ringCatSheaf) ≪≫
    (relativeDifferentialsIsoUnit k).symm
  isInvertible := Scheme.Modules.isInvertible_unit _

/-- The theta characteristic `O_{𝔸¹}` of the affine line `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`.
Catalogue: rt-def-theta-characteristic. -/
noncomputable def affineLineThetaCharacteristicRat :
    Scheme.ThetaCharacteristic (affineLine ℚ) :=
  affineLineThetaCharacteristic ℚ

end RT.Witnesses.AlgebraicGeometry.Curve.ThetaCharacteristic
