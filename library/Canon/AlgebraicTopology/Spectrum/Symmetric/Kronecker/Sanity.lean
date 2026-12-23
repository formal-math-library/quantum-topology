import Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker
import Canon.Lemmas.ComplementaryLemmas.GradedModules.Products
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

namespace SSet.SymmetricSpectrum.Kronecker.Sanity

open CategoryTheory MonoidalCategory TensorProduct SSet.SymmetricSpectrum ComplementaryLemmas
  ComplementaryLemmas.MultiplicativeTheory

variable (A : Type) [Ring A] [Algebra (ZMod 2) A]

/-- `Hom(𝔽₂, A) ≃+ A`, `f ↦ f 1` (the model's `π₀ HA ≅ A`). -/
noncomputable def evalOne : (𝟙_ (ModuleCat.{0} (ZMod 2)) ⟶ ModuleCat.of (ZMod 2) A) ≃+ A where
  toFun f := f 1
  invFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) A a)
  left_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul (ZMod 2) (f 1 : A)))
  right_inv a := one_smul (ZMod 2) a
  map_add' _ _ := rfl

/-- Every sign acts trivially on a map of `𝔽₂`-vector spaces. -/
theorem units_smul_eq {X Y : ModuleCat.{0} (ZMod 2)} (u : ℤˣ) (f : X ⟶ Y) : u • f = f := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ _
  · rw [Units.neg_smul, one_smul]
    ext x
    change -(f.hom x) = f.hom x
    exact ZModModule.neg_eq_self (f.hom x)

/-- The collapsed multiplicative theory on `𝔽₂`-vector spaces, with the ring object `A`.
Every sphere is the unit, so the theory is not ordinary. -/
noncomputable abbrev toy : MultiplicativeTheory (ModuleCat.{0} (ZMod 2)) A where
  sphere _ := 𝟙_ _
  sphereZero := Iso.refl _
  sphereAdd _ _ := λ_ _
  sphereAdd_zero_left _ := by
    simp only [Iso.refl_hom, id_whiskerRight, eqToHom_refl, Category.id_comp, Category.comp_id]
  sphereAdd_zero_right _ := by
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, eqToHom_refl, Category.id_comp,
      Category.comp_id, unitors_equal]
  sphereAdd_assoc _ _ _ := by
    simp only [eqToHom_refl, Category.comp_id]
    monoidal
  sphereAdd_comm _ _ := by
    rw [units_smul_eq, eqToHom_refl, Category.comp_id, braiding_tensorUnit_left]
    monoidal
  coeffSpectrum := ModuleCat.of (ZMod 2) A
  μ := ModuleCat.ofHom (LinearMap.mul' (ZMod 2) A)
  ι := ModuleCat.ofHom (Algebra.linearMap (ZMod 2) A)
  μ_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c =>
    mul_assoc (G := A) a b c
  ι_μ := ModuleCat.MonoidalCategory.tensor_ext fun r a =>
    (Algebra.smul_def (R := ZMod 2) (A := A) r a).symm
  μ_ι := ModuleCat.MonoidalCategory.tensor_ext fun a r =>
    (Algebra.commutes (R := ZMod 2) (A := A) r a).symm.trans
      (Algebra.smul_def (R := ZMod 2) (A := A) r a).symm
  coeff := evalOne A
  coeff_one := map_one (algebraMap (ZMod 2) A)
  coeff_mul _ _ := rfl

/-- The class of `a ∈ A` in `Hₖ(𝕊, A)` of the model. -/
noncomputable def hClass (a : A) (k : ℤ) : (toy A).homology (𝟙_ _) k :=
  (evalOne A).symm a ≫ (ρ_ (ModuleCat.of (ZMod 2) A)).inv

/-- The class of `b ∈ A` in `Hᵏ(𝕊, A)` of the model. -/
noncomputable def cClass (b : A) (k : ℤ) : (toy A).cohomology (𝟙_ _) k :=
  (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom ≫ (evalOne A).symm b

/-- For `X = 𝕊`, `⟨b, a⟩ = a · b`: the homology coefficient multiplies on the left
(`⟨f, x⟩ = μ ∘ (HA ∧ f) ∘ x`), in every degree.
Catalogue: ht-con-kronecker-pairing-3. -/
theorem kroneckerPairing_unit (a b : A) (k : ℤ) :
    (toy A).kroneckerPairing (𝟙_ _) k (cClass A b k ⊗ₜ hClass A a k) = a * b :=
  (by rw [one_smul, one_smul] : ((1 : ZMod 2) • a) * ((1 : ZMod 2) • b) = a * b)

/-- Characterisation: for `X = HA` and the identity class `1_HA ∈ H⁰(HA, A)`, the Kronecker
pairing is the multiplication: `⟨1_HA, a ⊗ c⟩ = a · c` (`⟨f, x⟩ = (E × f)_* x` at `f = 1`).
Catalogue: ht-con-kronecker-pairing-3. -/
theorem kroneckerPairing_identityClass (a c : A) :
    (toy A).kroneckerPairing (ModuleCat.of (ZMod 2) A) 0
      (((λ_ (ModuleCat.of (ZMod 2) A)).hom : (toy A).cohomology (ModuleCat.of (ZMod 2) A) 0) ⊗ₜ
        ((evalOne A).symm a ≫ (ρ_ (ModuleCat.of (ZMod 2) A)).inv ≫
          (ModuleCat.of (ZMod 2) A ◁ (evalOne A).symm c) :
            (toy A).homology (ModuleCat.of (ZMod 2) A) 0)) =
      a * c :=
  (by rw [one_smul, one_smul, one_smul] :
    ((1 : ZMod 2) • a) * ((1 : ZMod 2) • (1 : ZMod 2) • c) = a * c)

/-- Characterisation: the homology cross product of the classes of `a` and `a'` in `H₀(𝕊, A)` is
the class of `a · a'` (first factor on the left) in `H₀(𝕊 ∧ 𝕊, A)`.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem homologyCross_unit (a a' : A) :
    (toy A).homologyCross (hClass A a 0) (hClass A a' 0) (1 : ZMod 2) =
      (a * a') ⊗ₜ[ZMod 2] ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) :=
  congrArg (· ⊗ₜ[ZMod 2] ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)))
    (by rw [one_smul, one_smul] : ((1 : ZMod 2) • a) * ((1 : ZMod 2) • a') = a * a')

/-- Characterisation: the cohomology cross product of the classes of `b` and `b'` in `H⁰(𝕊, A)`
takes the value `b · b'` (first factor on the left) on the generator of `S⁰ ∧ 𝕊 ∧ 𝕊`.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem cohomologyCross_unit (b b' : A) :
    (toy A).cohomologyCross (cClass A b 0) (cClass A b' 0)
      ((1 : ZMod 2) ⊗ₜ[ZMod 2] ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2))) = b * b' :=
  (by rw [one_smul, one_smul] : ((1 : ZMod 2) • b) * ((1 : ZMod 2) • b') = b * b')

/-- Characterisation: the adjoint sends the class of `b` to the functional `a ↦ a · b`.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_unit (a b : A) (k : ℤ) :
    ((toy A).kroneckerAdjoint (𝟙_ _) k (cClass A b k)).1 (hClass A a k) = a * b :=
  kroneckerPairing_unit A a b k

/-- Non-instance: the adjoint does not kill the class of a nonzero `b`, so it is not the zero
map (this is not Proposition 6.28, which asserts bijectivity).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_ne_zero {b : A} (hb : b ≠ 0) (k : ℤ) :
    (toy A).kroneckerAdjoint (𝟙_ _) k (cClass A b k) ≠ 0 := by
  intro h
  have key := kroneckerAdjoint_unit A 1 b k
  rw [h, ZeroMemClass.coe_zero, AddMonoidHom.zero_apply, one_mul] at key
  exact hb key.symm

/-- Characterisation: in every theory, the left action is `×` with the class
`[a] ∈ H₀(𝕊, A)`, transported along `𝕊 ∧ X ≅ X` and `0 + k = k`.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem homologyActLeft_eq_cross {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) {X : T} {k : ℤ} (a : B) (x : S.homology X k) :
    S.homologyActLeft a x = eqToHom (congrArg S.sphere (zero_add k).symm) ≫
      S.homologyCross (S.homologyClass a) x ≫ (S.coeffSpectrum ◁ (λ_ X).hom) := by
  simp only [homologyActLeft, homologyCross, homologyClass, AddMonoidHom.mk'_apply,
    sphereAdd_zero_left_inv, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, tensorμ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- Characterisation: the left action of `a` on the class of `c` in `Hₖ(𝕊, A)` is the class of
`a · c` (`a` on the left), in every degree.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem homologyActLeft_hClass (a c : A) (k : ℤ) :
    ((toy A).homologyActLeft a (hClass A c k)) (1 : ZMod 2) = (a * c) ⊗ₜ[ZMod 2] (1 : ZMod 2) := by
  show ((1 : ZMod 2) • a * ((1 : ZMod 2) • c)) ⊗ₜ[ZMod 2] (1 : ZMod 2) = _
  rw [one_smul, one_smul]

/-- Characterisation: the right action of `a` on the class of `c` in `Hₖ(𝕊, A)` is the class
of `c · a` (`a` on the right), in every degree.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem homologyActRight_hClass (a c : A) (k : ℤ) :
    ((toy A).homologyActRight (hClass A c k) a) (1 : ZMod 2) = (c * a) ⊗ₜ[ZMod 2] (1 : ZMod 2) := by
  show ((1 : ZMod 2) • c * ((1 : ZMod 2) • a)) ⊗ₜ[ZMod 2] (1 : ZMod 2) = _
  rw [one_smul, one_smul]

/-- Characterisation: the right action of `a` on the class of `b` in `Hᵏ(𝕊, A)` takes the value
`b · a` on the generator.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem cohomologyActRight_cClass (a b : A) (k : ℤ) :
    ((toy A).cohomologyActRight (cClass A b k) a) ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) =
      b * a := by
  show ((1 : ZMod 2) • b) * ((1 : ZMod 2) • a) = _
  rw [one_smul, one_smul]

/-- Characterisation: the left action of `a` on the class of `b` in `Hᵏ(𝕊, A)` takes the value
`a · b` (`a` on the left) on the generator.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem cohomologyActLeft_cClass (a b : A) (k : ℤ) :
    ((toy A).cohomologyActLeft a (cClass A b k)) ((1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2)) =
      a * b := by
  show ((1 : ZMod 2) • a) * ((1 : ZMod 2) • b) = _
  rw [one_smul, one_smul]

/-- Characterisation ((6.18) at `E = HA`, the relation `a · ⟨f, x⟩ = ⟨f, a · x⟩` of p. 281): in
every theory, `⟨f, −⟩` is linear for the left action of `A` on `Hₖ(X, A)`; this is
the membership of `⟨f, −⟩` in `homologyDual` carried by `kroneckerAdjoint`.
Catalogue: ht-con-kronecker-pairing-3. -/
theorem kroneckerPairing_homologyActLeft {T : Type*} [Category T] [Preadditive T]
    [MonoidalCategory T] [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) (X : T) (k : ℤ) (f : S.cohomology X k) (a : B)
    (x : S.homology X k) :
    S.kroneckerPairing X k (f ⊗ₜ S.homologyActLeft a x) =
      a * S.kroneckerPairing X k (f ⊗ₜ x) :=
  (S.kroneckerAdjoint X k f).2 a x

/-- Characterisation: in every theory, `⟨[b], [a]⟩ = a · b` for the classes
`[b] ∈ H⁰(𝕊, A)` and `[a] ∈ H₀(𝕊, A)`: the homology coefficient multiplies on the left. Unlike
the collapsed model, where every sign is `1`, this pins the sign of the pairing.
Catalogue: ht-con-kronecker-pairing-3. -/
theorem kroneckerPairing_classes {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) (a b : B) :
    S.kroneckerPairing (𝟙_ T) 0 (S.cohomologyClass b ⊗ₜ S.homologyClass a) = a * b := by
  have hβ : (S.sphereAdd 0 0).inv ≫ (β_ (S.sphere 0) (S.sphere 0)).hom =
      (S.sphereAdd 0 0).inv := by
    have h := S.sphereAdd_comm 0 0
    rw [mul_zero, Int.negOnePow_zero, one_smul, eqToHom_refl, Category.comp_id] at h
    rw [← cancel_mono (S.sphereAdd 0 0).hom, Category.assoc, h]
  conv_rhs => rw [← S.coeff.apply_symm_apply a, ← S.coeff.apply_symm_apply b, ← S.coeff_mul]
  simp only [kroneckerPairing, liftAddHom_tmul, AddMonoidHom.mk'_apply, cohomologyClass,
    homologyClass]
  congr 1
  have e : (S.sphere 0 ◁ (S.coeff.symm a ≫ (ρ_ _).inv)) ≫ (α_ _ _ _).inv ≫
      ((β_ _ _).hom ▷ 𝟙_ T) ≫ (α_ _ _ _).hom ≫
        (S.coeffSpectrum ◁ ((ρ_ (S.sphere 0)).hom ≫ S.coeff.symm b)) =
      (β_ _ _).hom ≫ (S.coeff.symm a ⊗ₘ S.coeff.symm b) := by
    rw [tensorHom_def, ← BraidedCategory.braiding_naturality_right_assoc]
    monoidal
  simp only [eqToHom_refl, Category.id_comp]
  erw [reassoc_of% e, reassoc_of% hβ]

/-- Characterisation ((6.27)): in every theory, the adjoint sends `f` to the
functional `⟨f, −⟩`.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_apply {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B]
    (S : MultiplicativeTheory T B) (X : T) (k : ℤ) (f : S.cohomology X k) (x : S.homology X k) :
    (S.kroneckerAdjoint X k f).1 x = S.kroneckerPairing X k (f ⊗ₜ x) :=
  rfl

/-- Characterisation ((6.18) at `E = HA`): `⟨b, a · c⟩ = a · ⟨b, c⟩` at a possibly
noncommutative `A`; the functional `⟨f, −⟩` is `A`-linear for the left action.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_homologyActLeft (a b c : A) (k : ℤ) :
    ((toy A).kroneckerAdjoint (𝟙_ _) k (cClass A b k)).1
      ((toy A).homologyActLeft a (hClass A c k)) = a * (c * b) := by
  show ((1 : ZMod 2) • a * ((1 : ZMod 2) • c)) * ((1 : ZMod 2) • b) = _
  rw [one_smul, one_smul, one_smul, mul_assoc]

/-- Characterisation: `f ↦ ⟨f, −⟩` is right `A`-linear, `⟨b · a, c⟩ = ⟨b, c⟩ · a`, at a
possibly noncommutative `A`.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_cohomologyActRight (a b c : A) (k : ℤ) :
    ((toy A).kroneckerAdjoint (𝟙_ _) k ((toy A).cohomologyActRight (cClass A b k) a)).1
      (hClass A c k) = (c * b) * a := by
  show ((1 : ZMod 2) • c) * (((1 : ZMod 2) • b) * ((1 : ZMod 2) • a)) = _
  rw [one_smul, one_smul, one_smul, mul_assoc]

/-- Characterisation: on the right action, `⟨b, c · a⟩ = (c · a) · b`: the coefficient `a` sits
between `c` and `b`, so `⟨f, −⟩` is not right `A`-linear unless `a` and `b` commute.
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem kroneckerAdjoint_homologyActRight (a b c : A) (k : ℤ) :
    ((toy A).kroneckerAdjoint (𝟙_ _) k (cClass A b k)).1
      ((toy A).homologyActRight (hClass A c k) a) = (c * a) * b := by
  show ((1 : ZMod 2) • c * ((1 : ZMod 2) • a)) * ((1 : ZMod 2) • b) = _
  rw [one_smul, one_smul, one_smul]

/-- Non-instance: at `A` the 2 × 2 matrices over `𝔽₂`, `⟨f, x · a⟩ = ⟨f, x⟩ · a` fails for the
right action; the adjoint's codomain is the maps linear for the LEFT action (`homologyDual`).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem not_kroneckerAdjoint_homologyActRight :
    ¬ ∀ (a b c : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      ((toy _).kroneckerAdjoint (𝟙_ _) 0 (cClass _ b 0)).1
          ((toy _).homologyActRight (hClass _ c 0) a) =
        ((toy _).kroneckerAdjoint (𝟙_ _) 0 (cClass _ b 0)).1 (hClass _ c 0) * a := by
  intro h
  have key := h !![0, 1; 0, 0] !![0, 0; 1, 0] 1
  rw [kroneckerAdjoint_homologyActRight, kroneckerAdjoint_unit, one_mul, one_mul] at key
  have := congrFun (congrFun key 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one] at this
  norm_num at this

/-- The spheres of the collapsed data over the ℤ-modules: every sphere is the unit `ℤ`, and
`Sᵏ ∧ Sˡ ≅ Sᵏ⁺ˡ` is the left unitor. -/
abbrev intSphere : ℤ → ModuleCat.{0} ℤ := fun _ => 𝟙_ _

/-- Non-instance: the ℤ-collapsed data (every sphere the unit of ℤ-modules, `sphereAdd` the left
unitor) fails the twist-sign field `sphereAdd_comm`: at `k = l = 1` it would force `1 = −1` in
`ℤ`. So the field is not vacuous, and this data is no multiplicative theory.
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
theorem not_sphereAdd_comm_int :
    ¬ ∀ k l : ℤ, ((β_ (intSphere k) (intSphere l)).hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom :
        intSphere k ⊗ intSphere l ⟶ intSphere (l + k)) =
      (k * l).negOnePow • ((λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫
        eqToHom (congrArg intSphere (add_comm k l))) := by
  intro h
  have key := h 1 1
  simp only [intSphere, eqToHom_refl, Category.comp_id, braiding_tensorUnit_left,
    Category.assoc, mul_one, Int.negOnePow_one,
    Units.neg_smul, one_smul] at key
  have := congrArg (fun f => f.hom ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) key
  change (1 : ℤ) • (1 : ℤ) = -((1 : ℤ) • (1 : ℤ)) at this
  norm_num at this

/-- The collapsed theory is not ordinary: its sphere has homology `A` in every degree. -/
theorem toy_not_isOrdinary [Nontrivial A] : ¬ (toy A).IsOrdinary := fun h =>
  one_ne_zero (α := A) <| (evalOne A).symm.injective <| (h 1 one_ne_zero _).trans
    (map_zero (evalOne A).symm).symm

section Ordinary

variable {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T] [MonoidalPreadditive T]
  [SymmetricCategory T] {B : Type*} [Ring B]

/-- The homology of `𝕊` in an ordinary theory vanishes in every degree but `0`. -/
theorem homology_unit_eq_zero {S : MultiplicativeTheory T B} (h : S.IsOrdinary) {k : ℤ} (hk : k ≠ 0)
    (x : S.homology (𝟙_ T) k) : x = 0 := by
  rw [← cancel_mono (ρ_ S.coeffSpectrum).hom, Limits.zero_comp]
  exact h k hk _

/-- The cohomology of `𝕊` in an ordinary theory vanishes in every degree but `0`. -/
theorem cohomology_unit_eq_zero {S : MultiplicativeTheory T B} (h : S.IsOrdinary) {k : ℤ}
    (hk : k ≠ 0) (x : S.cohomology (𝟙_ T) k) : x = 0 := by
  rw [← cancel_epi (ρ_ (S.sphere (-k))).inv, Limits.comp_zero]
  exact h (-k) (neg_ne_zero.2 hk) _

/-- `H₀(𝕊, A) ≅ A`. -/
noncomputable def homologyUnitEquiv (S : MultiplicativeTheory T B) : S.homology (𝟙_ T) 0 ≃+ B :=
  AddEquiv.trans { toFun x := x ≫ (ρ_ S.coeffSpectrum).hom
                   invFun x := x ≫ (ρ_ S.coeffSpectrum).inv
                   left_inv x := by simp
                   right_inv x := by simp
                   map_add' x y := by simp } S.coeff

/-- The spheres are invertible. -/
noncomputable def sphereInv (S : MultiplicativeTheory T B) (k : ℤ) :
    S.sphere k ⊗ S.sphere (-k) ≅ 𝟙_ T :=
  S.sphereAdd k (-k) ≪≫ eqToIso (congrArg S.sphere (add_neg_cancel k)) ≪≫ S.sphereZero

/-- Tensoring with a sphere loses no map. -/
theorem whiskerRight_sphere_injective (S : MultiplicativeTheory T B) (k : ℤ) {X Y : T}
    {f g : X ⟶ Y} (h : f ▷ S.sphere k = g ▷ S.sphere k) : f = g := by
  have key (f : X ⟶ Y) : f = (ρ_ X).inv ≫ (X ◁ (sphereInv S k).inv) ≫ (α_ _ _ _).inv ≫
      ((f ▷ S.sphere k) ▷ S.sphere (-k)) ≫ (α_ _ _ _).hom ≫ (Y ◁ (sphereInv S k).hom) ≫
        (ρ_ Y).hom := by
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [key f, key g, h]

/-- The homology of the sphere `Sˡ` in an ordinary theory vanishes in every degree but `l`. -/
theorem homology_sphere_eq_zero {S : MultiplicativeTheory T B} (h : S.IsOrdinary) {k l : ℤ}
    (hk : k ≠ l) (x : S.homology (S.sphere l) k) : x = 0 := by
  refine whiskerRight_sphere_injective S (-l) ?_
  rw [MonoidalPreadditive.zero_whiskerRight, ← cancel_epi (S.sphereAdd k (-l)).inv,
    ← cancel_mono ((α_ _ _ _).hom ≫ (_ ◁ (sphereInv S l).hom) ≫ (ρ_ S.coeffSpectrum).hom),
    Limits.comp_zero, Limits.zero_comp]
  exact h _ (by omega) _

/-- An ordinary theory with nonzero coefficients tells the spheres apart. -/
theorem eq_of_sphere_iso {S : MultiplicativeTheory T B} (h : S.IsOrdinary) [Nontrivial B] {k l : ℤ}
    (e : S.sphere k ≅ S.sphere l) : k = l := by
  by_contra hk
  have h₀ : (λ_ (S.sphere k)).inv ≫ (S.ι ▷ S.sphere k) ≫ (S.coeffSpectrum ◁ e.hom) = 0 :=
    homology_sphere_eq_zero h hk _
  have h₁ : S.ι = 0 := whiskerRight_sphere_injective S k <| by
    rw [← cancel_epi (λ_ (S.sphere k)).inv, ← cancel_mono (S.coeffSpectrum ◁ e.hom), Category.assoc,
      h₀, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.zero_comp]
  have h₂ := S.coeff_one
  rw [h₁, Limits.comp_zero, map_zero] at h₂
  exact zero_ne_one h₂

end Ordinary

section Graded

open ComplementaryLemmas.GradedModules ComplementaryLemmas.GradedModules.GradedMod

variable {R : Type} [CommRing R] {B : Type} [Ring B] [Algebra R B] {X Y : GradedMod R} {k l : ℤ}

variable (B) in
/-- The graded abelian groups carry an ordinary theory with coefficients in every ring. Its spheres
are the groups `ℤ` in one degree. -/
theorem exists_isOrdinary : ∃ S : MultiplicativeTheory (GradedMod ℤ) B, S.IsOrdinary :=
  ⟨theory ℤ B, theory_isOrdinary ℤ B⟩

/-- The exterior product of graded modules is `(a ⊗ v) × (b ⊗ w) = ab ⊗ (v ⊗ w)`. -/
theorem homologyCross_graded (a b : B) {v : X.carrier} (hv : v ∈ X.piece k) {w : Y.carrier}
    (hw : w ∈ Y.piece l) :
    (theory R B).homologyCross (homologyTmul a hv) (homologyTmul b hw) =
      homologyTmul (a * b) (tmul_mem (n := k + l) rfl hv hw) :=
  homologyCross_tmul a b hv hw

/-- The exterior product in cohomology is `(f × g)(v ⊗ w) = (−1)ᵏˡ f(v) g(w)`, for classes of
degrees `k` and `l`. -/
theorem cohomologyCross_graded (f : (theory R B).cohomology X k) (g : (theory R B).cohomology Y l)
    {v : X.carrier} (hv : v ∈ X.piece k) (w : Y.carrier) :
    cohomologyEval ((theory R B).cohomologyCross f g) (v ⊗ₜ[R] w) =
      (k * l).negOnePow • (cohomologyEval f v * cohomologyEval g w) :=
  cohomologyCross_tmul f g hv w

/-- The Kronecker pairing of graded modules is `⟨f, a ⊗ v⟩ = a f(v)`. -/
theorem kroneckerPairing_graded (f : (theory R B).cohomology X k) (a : B) {v : X.carrier}
    (hv : v ∈ X.piece k) :
    (theory R B).kroneckerPairing X k (f ⊗ₜ homologyTmul a hv) = a * cohomologyEval f v :=
  kroneckerPairing_tmul f a hv

end Graded

/-- Two ordinary settings over the same localization `γ` have the same spheres. -/
theorem nonempty_sphere_iso {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B] (S S' : OrdinarySetting T B)
    (e : S.γ ≅ S'.γ) (k : ℤ) : Nonempty (S.sphere k ≅ S'.sphere k) := by
  have hn (n : ℕ) : Nonempty (S.sphere n ≅ S'.sphere n) := by
    induction n with
    | zero => exact ⟨S.sphereZero ≪≫ S'.sphereZero.symm⟩
    | succ n ih =>
      obtain ⟨i⟩ := ih
      exact ⟨(S.sphereAdd n 1).symm ≪≫ (i ⊗ᵢ (S.circleIso.symm ≪≫ e.app _ ≪≫ S'.circleIso)) ≪≫
        S'.sphereAdd n 1⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact hn n
  · obtain ⟨i⟩ := hn n
    exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (sphereInv S'.toMultiplicativeTheory n).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _ ≪≫ whiskerRightIso i.symm _ ≪≫
        sphereInv S.toMultiplicativeTheory n) _ ≪≫ λ_ _⟩

/-- Two ordinary settings over the same localization `γ` have the same homology groups. -/
theorem nonempty_homology_addEquiv {T : Type*} [Category T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] {B : Type*} [Ring B] (S S' : OrdinarySetting T B)
    (e : S.γ ≅ S'.γ) (X : T) (k : ℤ) : Nonempty (S.homology X k ≃+ S'.homology X k) := by
  obtain ⟨i⟩ := nonempty_sphere_iso S S' e k
  let j := S.coeffIso.symm ≪≫ e.app _ ≪≫ S'.coeffIso
  exact ⟨{ toFun x := i.inv ≫ x ≫ (j.hom ▷ X)
           invFun x := i.hom ≫ x ≫ (j.inv ▷ X)
           left_inv x := by simp [← comp_whiskerRight]
           right_inv x := by simp [← comp_whiskerRight]
           map_add' x y := by simp }⟩

end SSet.SymmetricSpectrum.Kronecker.Sanity
