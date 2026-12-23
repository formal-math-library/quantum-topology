import Canon.Algebra.Homology.MatrixFactorization.TensorProduct
import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Canon.Algebra.Homology.MatrixFactorization.SharedTensor.Sanity
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Tests for base change of duplexes

`Duplex.baseChange f M` extends the scalars of a duplex `M` with potential `w` over `R` along a
ring homomorphism `f : R → S`; the result is a duplex over `S` with potential `f w`.

* On elementary tensors both differentials act on the right factor
  (`baseChange_d₀_tmul`, `baseChange_d₁_tmul`).
* The base change of the rank-one factorization `{a, b}` is `{f a, f b}`
  (`nonempty_baseChange_rankOne_iso`); on the generator `1 ⊗ 1` its first differential is
  multiplication by `f a` (`baseChange_rankOne_d₀_one_tmul_one`), and its differentials vanish
  exactly when `f a = 0`, respectively `f b = 0` (`baseChange_rankOne_d₀_eq_zero_iff`,
  `baseChange_rankOne_d₁_eq_zero_iff`).
* Along `R → R/I` the result is `M/IM` (`baseChange_quotient`).
* Free components stay free (`free_baseChange_X₀`, `free_baseChange_X₁`).
* Along `ℤ → ZMod 2` the factorization `{2, 3}` of `6` becomes `{0, 1}`: its first differential
  vanishes and its second does not (`baseChange_rankOne_two_three_d₀`,
  `baseChange_rankOne_two_three_d₁_ne`), so it is not the base change of `{3, 2}`
  (`not_nonempty_baseChange_rankOne_iso_swap`).

The tensor product over shared variables of the source is recovered from two base changes:

* For factorizations `M` over `K⟦x, y⟧` and `N` over `K⟦y, z⟧`, the tensor product of their base
  changes to `K⟦x, y, z⟧` follows the rule `d (m ⊗ n) = d m ⊗ n + (-1)ⁱ m ⊗ d n` in the four pairs
  of degrees.
* It is the completed tensor product `Duplex.completedTensor` over `K⟦x, y, z⟧`, from which
  `MatrixFactorization.HomotopyCategory.tensorShared` is made
  (`sharedProduct_iso_completedTensor`).
-/

namespace Duplex

section BaseChange

universe v u

open CategoryTheory TensorProduct

variable {R S : Type u} [CommRing R] [CommRing S] {w : R}

/-- On an elementary tensor, the differential `X₀ → X₁` of a base change is the differential of
the duplex on the right factor. -/
theorem baseChange_d₀_tmul (f : R →+* S) (M : Duplex.{v} R w) (s : S) (m : M.X₀) :
    letI := f.toAlgebra
    (M.baseChange f).d₀ (s ⊗ₜ[R] m) = s ⊗ₜ[R] M.d₀ m :=
  rfl

/-- On an elementary tensor, the differential `X₁ → X₀` of a base change is the differential of
the duplex on the right factor. -/
theorem baseChange_d₁_tmul (f : R →+* S) (M : Duplex.{v} R w) (s : S) (m : M.X₁) :
    letI := f.toAlgebra
    (M.baseChange f).d₁ (s ⊗ₜ[R] m) = s ⊗ₜ[R] M.d₁ m :=
  rfl

private theorem one_tmul_eq_zero_iff_mem {X : Type v} [AddCommGroup X] [Module R X] (I : Ideal R)
    (m : X) : (1 : R ⧸ I) ⊗ₜ[R] m = 0 ↔ m ∈ I • (⊤ : Submodule R X) := by
  refine (quotTensorEquivQuotSMul X I).map_eq_zero_iff.symm.trans ?_
  rw [← map_one (Ideal.Quotient.mk I), quotTensorEquivQuotSMul_mk_tmul, one_smul,
    Submodule.Quotient.mk_eq_zero]

/-- Along `R → R/I` the base change of `M` is `M/IM`: in both degrees the map `m ↦ 1 ⊗ m` is onto
and its kernel is `IM`. -/
theorem baseChange_quotient (I : Ideal R) (M : Duplex.{v} R w) :
    letI := (Ideal.Quotient.mk I).toAlgebra
    ((∀ x : (M.baseChange (Ideal.Quotient.mk I)).X₀, ∃ m : M.X₀, (1 : R ⧸ I) ⊗ₜ[R] m = x) ∧
      ∀ m : M.X₀, ((1 : R ⧸ I) ⊗ₜ[R] m : (M.baseChange (Ideal.Quotient.mk I)).X₀) = 0 ↔
        m ∈ I • (⊤ : Submodule R M.X₀)) ∧
    (∀ x : (M.baseChange (Ideal.Quotient.mk I)).X₁, ∃ m : M.X₁, (1 : R ⧸ I) ⊗ₜ[R] m = x) ∧
      ∀ m : M.X₁, ((1 : R ⧸ I) ⊗ₜ[R] m : (M.baseChange (Ideal.Quotient.mk I)).X₁) = 0 ↔
        m ∈ I • (⊤ : Submodule R M.X₁) :=
  ⟨⟨TensorProduct.mk_surjective R M.X₀ _ Ideal.Quotient.mk_surjective,
    one_tmul_eq_zero_iff_mem I⟩,
    TensorProduct.mk_surjective R M.X₁ _ Ideal.Quotient.mk_surjective, one_tmul_eq_zero_iff_mem I⟩

/-- The base change along `f` of the rank-one factorization `{a, b}` is the rank-one
factorization `{f a, f b}`. -/
theorem nonempty_baseChange_rankOne_iso (f : R →+* S) (a b : R) (hw : a * b = w) :
    Nonempty ((rankOne a b hw).baseChange f ≅
      rankOne (f a) (f b) (show f a * f b = f w by rw [← map_mul, hw])) := by
  let _ := f.toAlgebra
  let e : S ⊗[R] R ≃ₗ[S] S := TensorProduct.AlgebraTensorModule.rid R S S
  have key (c : R) (x : S ⊗[R] R) :
      e ((c • LinearMap.id (R := R) (M := R)).baseChange S x) = f c • e x := by
    induction x with
    | zero => simp
    | tmul s r =>
      simp only [e, LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul]
      rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul]
      ring
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  have key' (c : R) (y : S) :
      e.symm (f c • y) = (c • LinearMap.id (R := R) (M := R)).baseChange S (e.symm y) :=
    e.injective (by rw [key, e.apply_symm_apply, e.apply_symm_apply])
  exact ⟨{ hom := ⟨e.toLinearMap, e.toLinearMap, LinearMap.ext (key a), LinearMap.ext (key b)⟩
           inv := ⟨e.symm.toLinearMap, e.symm.toLinearMap, LinearMap.ext (key' a),
             LinearMap.ext (key' b)⟩
           hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
             (LinearMap.ext e.symm_apply_apply)
           inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)
             (LinearMap.ext e.apply_symm_apply) }⟩

/-- On the generator `1 ⊗ 1`, the first differential of the base change of `{a, b}` is
multiplication by `f a`, with no sign. -/
theorem baseChange_rankOne_d₀_one_tmul_one (f : R →+* S) (a b : R) (hw : a * b = w) :
    letI := f.toAlgebra
    ((rankOne a b hw).baseChange f).d₀ ((1 : S) ⊗ₜ[R] (1 : R)) =
      f a • ((1 : S) ⊗ₜ[R] (1 : R)) := by
  let _ := f.toAlgebra
  change (1 : S) ⊗ₜ[R] (a • (1 : R)) = f a • ((1 : S) ⊗ₜ[R] (1 : R))
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
    RingHom.algebraMap_toAlgebra, smul_eq_mul]

/-- Isomorphic duplexes have vanishing first differentials together. -/
theorem d₀_eq_zero_iff_of_iso {M N : Duplex.{v} R w} (φ : M ≅ N) : M.d₀ = 0 ↔ N.d₀ = 0 := by
  have e₀ : φ.hom.f₀ ∘ₗ φ.inv.f₀ = LinearMap.id := congrArg Hom.f₀ φ.inv_hom_id
  have e₁ : φ.inv.f₁ ∘ₗ φ.hom.f₁ = LinearMap.id := congrArg Hom.f₁ φ.hom_inv_id
  have hc := φ.hom.comm₀
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc N.d₀ = N.d₀ ∘ₗ (φ.hom.f₀ ∘ₗ φ.inv.f₀) := by rw [e₀, LinearMap.comp_id]
      _ = (φ.hom.f₁ ∘ₗ M.d₀) ∘ₗ φ.inv.f₀ := by rw [hc, LinearMap.comp_assoc]
      _ = 0 := by rw [h, LinearMap.comp_zero, LinearMap.zero_comp]
  · calc M.d₀ = (φ.inv.f₁ ∘ₗ φ.hom.f₁) ∘ₗ M.d₀ := by rw [e₁, LinearMap.id_comp]
      _ = φ.inv.f₁ ∘ₗ (N.d₀ ∘ₗ φ.hom.f₀) := by rw [LinearMap.comp_assoc, hc]
      _ = 0 := by rw [h, LinearMap.zero_comp, LinearMap.comp_zero]

/-- Isomorphic duplexes have vanishing second differentials together. -/
theorem d₁_eq_zero_iff_of_iso {M N : Duplex.{v} R w} (φ : M ≅ N) : M.d₁ = 0 ↔ N.d₁ = 0 := by
  have e₁ : φ.hom.f₁ ∘ₗ φ.inv.f₁ = LinearMap.id := congrArg Hom.f₁ φ.inv_hom_id
  have e₀ : φ.inv.f₀ ∘ₗ φ.hom.f₀ = LinearMap.id := congrArg Hom.f₀ φ.hom_inv_id
  have hc := φ.hom.comm₁
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc N.d₁ = N.d₁ ∘ₗ (φ.hom.f₁ ∘ₗ φ.inv.f₁) := by rw [e₁, LinearMap.comp_id]
      _ = (φ.hom.f₀ ∘ₗ M.d₁) ∘ₗ φ.inv.f₁ := by rw [hc, LinearMap.comp_assoc]
      _ = 0 := by rw [h, LinearMap.comp_zero, LinearMap.zero_comp]
  · calc M.d₁ = (φ.inv.f₀ ∘ₗ φ.hom.f₀) ∘ₗ M.d₁ := by rw [e₀, LinearMap.id_comp]
      _ = φ.inv.f₀ ∘ₗ (N.d₁ ∘ₗ φ.hom.f₁) := by rw [LinearMap.comp_assoc, hc]
      _ = 0 := by rw [h, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The first differential of the base change of `{a, b}` vanishes exactly when `f a = 0`. -/
theorem baseChange_rankOne_d₀_eq_zero_iff (f : R →+* S) (a b : R) (hw : a * b = w) :
    ((rankOne a b hw).baseChange f).d₀ = 0 ↔ f a = 0 := by
  obtain ⟨φ⟩ := nonempty_baseChange_rankOne_iso f a b hw
  exact (d₀_eq_zero_iff_of_iso φ).trans
    ⟨fun h => (mul_one (f a)).symm.trans (LinearMap.congr_fun h (1 : S)),
      fun h => smul_eq_zero_of_left h _⟩

/-- The second differential of the base change of `{a, b}` vanishes exactly when `f b = 0`. -/
theorem baseChange_rankOne_d₁_eq_zero_iff (f : R →+* S) (a b : R) (hw : a * b = w) :
    ((rankOne a b hw).baseChange f).d₁ = 0 ↔ f b = 0 := by
  obtain ⟨φ⟩ := nonempty_baseChange_rankOne_iso f a b hw
  exact (d₁_eq_zero_iff_of_iso φ).trans
    ⟨fun h => (mul_one (f b)).symm.trans (LinearMap.congr_fun h (1 : S)),
      fun h => smul_eq_zero_of_left h _⟩

/-- Base change keeps the even component free. -/
theorem free_baseChange_X₀ (f : R →+* S) (M : Duplex.{v} R w) [Module.Free R M.X₀] :
    Module.Free S (M.baseChange f).X₀ :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Free S (S ⊗[R] M.X₀))

/-- Base change keeps the odd component free. -/
theorem free_baseChange_X₁ (f : R →+* S) (M : Duplex.{v} R w) [Module.Free R M.X₁] :
    Module.Free S (M.baseChange f).X₁ :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Free S (S ⊗[R] M.X₁))

/-- Reducing the factorization `{2, 3}` of `6` over `ℤ` modulo `2` kills the first
differential. -/
theorem baseChange_rankOne_two_three_d₀ :
    ((rankOne (2 : ℤ) 3 (w := 6) (by norm_num)).baseChange (Int.castRingHom (ZMod 2))).d₀ = 0 :=
  (baseChange_rankOne_d₀_eq_zero_iff _ _ _ _).2 (by decide)

/-- Reducing the factorization `{2, 3}` of `6` over `ℤ` modulo `2` keeps the second
differential nonzero. -/
theorem baseChange_rankOne_two_three_d₁_ne :
    ((rankOne (2 : ℤ) 3 (w := 6) (by norm_num)).baseChange (Int.castRingHom (ZMod 2))).d₁ ≠ 0 :=
  fun h => absurd ((baseChange_rankOne_d₁_eq_zero_iff _ _ _ _).1 h) (by decide)

/-- Modulo `2` the factorizations `{2, 3}` and `{3, 2}` of `6` are not isomorphic: base change
does not forget which differential is which. -/
theorem not_nonempty_baseChange_rankOne_iso_swap :
    ¬ Nonempty ((rankOne (2 : ℤ) 3 (w := 6) (by norm_num)).baseChange (Int.castRingHom (ZMod 2)) ≅
      (rankOne (3 : ℤ) 2 (w := 6) (by norm_num)).baseChange (Int.castRingHom (ZMod 2))) :=
  fun ⟨ψ⟩ => absurd ((baseChange_rankOne_d₀_eq_zero_iff _ _ _ _).1
    ((d₀_eq_zero_iff_of_iso ψ).1 baseChange_rankOne_two_three_d₀)) (by decide)

end BaseChange

end Duplex

namespace MatrixFactorization.BaseChangeSanity

universe v u

open CategoryTheory TensorProduct

noncomputable section

variable {K X Y Z : Type u} [CommRing K]

variable (K X Y Z) in
/-- The inclusion of `K⟦x, y⟧` in `K⟦x, y, z⟧`. -/
abbrev inclLeft : MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries ((X ⊕ Y) ⊕ Z) K :=
  (MvPowerSeries.rename (.inl : X ⊕ Y ↪ (X ⊕ Y) ⊕ Z)).toRingHom

variable (K X Y Z) in
/-- The inclusion of `K⟦y, z⟧` in `K⟦x, y, z⟧`. -/
abbrev inclRight : MvPowerSeries (Y ⊕ Z) K →+* MvPowerSeries ((X ⊕ Y) ⊕ Z) K :=
  (MvPowerSeries.rename
    (Function.Embedding.sumMap (.inr : Y ↪ X ⊕ Y) (.refl Z))).toRingHom

section General

variable {S : Type u} [CommRing S] {a b c : S} (M : Duplex.{v} S a) (N : Duplex.{v} S b)
  (h : a + b = c)

/-- The Koszul rule on `M⁰ ⊗ N⁰`. -/
theorem tensorProduct_d₀_even (m : M.X₀) (n : N.X₀) :
    (M.tensorProduct N h).d₀ (m ⊗ₜ[S] n, 0) = (m ⊗ₜ[S] N.d₀ n, M.d₀ m ⊗ₜ[S] n) := by
  change ((map LinearMap.id N.d₀).coprod (map M.d₁ LinearMap.id) (m ⊗ₜ n, 0),
    (map M.d₀ LinearMap.id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₁) (m ⊗ₜ n, 0)) = _
  simp only [LinearMap.coprod_apply, map_zero, add_zero,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- The Koszul rule on `M¹ ⊗ N¹`. -/
theorem tensorProduct_d₀_odd (m : M.X₁) (n : N.X₁) :
    (M.tensorProduct N h).d₀ (0, m ⊗ₜ[S] n) = (M.d₁ m ⊗ₜ[S] n, -(m ⊗ₜ[S] N.d₁ n)) := by
  change ((map LinearMap.id N.d₀).coprod (map M.d₁ LinearMap.id) (0, m ⊗ₜ n),
    (map M.d₀ LinearMap.id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₁) (0, m ⊗ₜ n)) = _
  simp only [LinearMap.coprod_apply, LinearMap.neg_apply, map_zero, zero_add,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- The Koszul rule on `M⁰ ⊗ N¹`. -/
theorem tensorProduct_d₁_even (m : M.X₀) (n : N.X₁) :
    (M.tensorProduct N h).d₁ (m ⊗ₜ[S] n, 0) = (m ⊗ₜ[S] N.d₁ n, M.d₀ m ⊗ₜ[S] n) := by
  change ((map LinearMap.id N.d₁).coprod (map M.d₁ LinearMap.id) (m ⊗ₜ n, 0),
    (map M.d₀ LinearMap.id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₀) (m ⊗ₜ n, 0)) = _
  simp only [LinearMap.coprod_apply, map_zero, add_zero,
    TensorProduct.map_tmul, LinearMap.id_apply]

/-- The Koszul rule on `M¹ ⊗ N⁰`. -/
theorem tensorProduct_d₁_odd (m : M.X₁) (n : N.X₀) :
    (M.tensorProduct N h).d₁ (0, m ⊗ₜ[S] n) = (M.d₁ m ⊗ₜ[S] n, -(m ⊗ₜ[S] N.d₀ n)) := by
  change ((map LinearMap.id N.d₁).coprod (map M.d₁ LinearMap.id) (0, m ⊗ₜ n),
    (map M.d₀ LinearMap.id).coprod (-map (LinearMap.id (M := M.X₁)) N.d₀) (0, m ⊗ₜ n)) = _
  simp only [LinearMap.coprod_apply, LinearMap.neg_apply, map_zero, zero_add,
    TensorProduct.map_tmul, LinearMap.id_apply]

end General

section Laws

variable (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K) (w₃ : MvPowerSeries Z K)
  (P : MatrixFactorization.{u} (MvPowerSeries (X ⊕ Y) K)
    (MvPowerSeries.rename (.inl : X ↪ X ⊕ Y) w₁ - MvPowerSeries.rename (.inr : Y ↪ X ⊕ Y) w₂))
  (Q : MatrixFactorization.{u} (MvPowerSeries (Y ⊕ Z) K)
    (MvPowerSeries.rename (.inl : Y ↪ Y ⊕ Z) w₂ - MvPowerSeries.rename (.inr : Z ↪ Y ⊕ Z) w₃))

/-- In `K⟦x, y, z⟧` the images of the two potentials add up to `w₁(x) - w₃(z)`. -/
theorem inclLeft_add_inclRight :
    inclLeft K X Y Z (MvPowerSeries.rename (.inl : X ↪ X ⊕ Y) w₁ -
        MvPowerSeries.rename (.inr : Y ↪ X ⊕ Y) w₂) +
      inclRight K X Y Z (MvPowerSeries.rename (.inl : Y ↪ Y ⊕ Z) w₂ -
        MvPowerSeries.rename (.inr : Z ↪ Y ⊕ Z) w₃) =
      MvPowerSeries.rename (Function.Embedding.inl.trans .inl : X ↪ (X ⊕ Y) ⊕ Z) w₁ -
        MvPowerSeries.rename (.inr : Z ↪ (X ⊕ Y) ⊕ Z) w₃ := by
  simp only [inclLeft, inclRight, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
    MvPowerSeries.rename_rename]
  exact sub_add_sub_cancel _ _ _

/-- The tensor product over `K⟦x, y, z⟧` of the base changes of `M` and `N`. -/
abbrev sharedProduct :
    Duplex.{u} (MvPowerSeries ((X ⊕ Y) ⊕ Z) K)
      (MvPowerSeries.rename (Function.Embedding.inl.trans .inl : X ↪ (X ⊕ Y) ⊕ Z) w₁ -
        MvPowerSeries.rename (.inr : Z ↪ (X ⊕ Y) ⊕ Z) w₃) :=
  (P.obj.baseChange (inclLeft K X Y Z)).tensorProduct (Q.obj.baseChange (inclRight K X Y Z))
    (inclLeft_add_inclRight w₁ w₂ w₃)

/-- For `m ∈ M⁰` and `n ∈ N⁰`, extended to `K⟦x, y, z⟧`: `d (m ⊗ n) = d m ⊗ n + m ⊗ d n`. -/
theorem sharedProduct_d₀_tmul_even (m : (P.obj.baseChange (inclLeft K X Y Z)).X₀)
    (n : (Q.obj.baseChange (inclRight K X Y Z)).X₀) :
    (sharedProduct w₁ w₂ w₃ P Q).d₀
        (m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n, 0) =
      (m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] (Q.obj.baseChange (inclRight K X Y Z)).d₀ n,
        (P.obj.baseChange (inclLeft K X Y Z)).d₀ m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n) :=
  tensorProduct_d₀_even _ _ (inclLeft_add_inclRight w₁ w₂ w₃) m n

/-- For `m ∈ M¹` and `n ∈ N¹`: `d (m ⊗ n) = d m ⊗ n - m ⊗ d n`. -/
theorem sharedProduct_d₀_tmul_odd (m : (P.obj.baseChange (inclLeft K X Y Z)).X₁)
    (n : (Q.obj.baseChange (inclRight K X Y Z)).X₁) :
    (sharedProduct w₁ w₂ w₃ P Q).d₀
        (0, m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n) =
      ((P.obj.baseChange (inclLeft K X Y Z)).d₁ m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n,
        -(m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] (Q.obj.baseChange (inclRight K X Y Z)).d₁ n)) :=
  tensorProduct_d₀_odd _ _ (inclLeft_add_inclRight w₁ w₂ w₃) m n

/-- For `m ∈ M⁰` and `n ∈ N¹`: `d (m ⊗ n) = d m ⊗ n + m ⊗ d n`. -/
theorem sharedProduct_d₁_tmul_even (m : (P.obj.baseChange (inclLeft K X Y Z)).X₀)
    (n : (Q.obj.baseChange (inclRight K X Y Z)).X₁) :
    (sharedProduct w₁ w₂ w₃ P Q).d₁
        (m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n, 0) =
      (m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] (Q.obj.baseChange (inclRight K X Y Z)).d₁ n,
        (P.obj.baseChange (inclLeft K X Y Z)).d₀ m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n) :=
  tensorProduct_d₁_even _ _ (inclLeft_add_inclRight w₁ w₂ w₃) m n

/-- For `m ∈ M¹` and `n ∈ N⁰`: `d (m ⊗ n) = d m ⊗ n - m ⊗ d n`. -/
theorem sharedProduct_d₁_tmul_odd (m : (P.obj.baseChange (inclLeft K X Y Z)).X₁)
    (n : (Q.obj.baseChange (inclRight K X Y Z)).X₀) :
    (sharedProduct w₁ w₂ w₃ P Q).d₁
        (0, m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n) =
      ((P.obj.baseChange (inclLeft K X Y Z)).d₁ m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] n,
        -(m ⊗ₜ[MvPowerSeries ((X ⊕ Y) ⊕ Z) K] (Q.obj.baseChange (inclRight K X Y Z)).d₀ n)) :=
  tensorProduct_d₁_odd _ _ (inclLeft_add_inclRight w₁ w₂ w₃) m n

end Laws

section Comparison

open MatrixFactorization.HomotopyCategory.tensorShared

attribute [local instance] tensorModule tensorAlgebra restrictedModule_isScalarTower
attribute [local instance 10] restrictedModule

variable {C A B S : Type} [CommRing C] [CommRing A] [CommRing B] [CommRing S]
  [Algebra C A] [Algebra C B] [Algebra C S] [Algebra A S] [Algebra B S]
  [IsScalarTower C A S] [IsScalarTower C B S]

/-- For free modules, extending to `S` and tensoring there is the completed tensor product: the
isomorphism sends `(1 ⊗ m) ⊗ (1 ⊗ n)` to `1 ⊗ (m ⊗ n)`. -/
theorem exists_linearEquiv_completedTensor (M : ModuleCat.{0} A) (N : ModuleCat.{0} B)
    [Module.Free A M] [Module.Free B N] :
    ∃ e : (S ⊗[A] M) ⊗[S] (S ⊗[B] N) ≃ₗ[S] CompletedTensor C A B S M N,
      ∀ m n, e (((1 : S) ⊗ₜ[A] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] n)) = CompletedTensor.tmul 1 m n := by
  let bM := Module.Free.chooseBasis A M
  let bN := Module.Free.chooseBasis B N
  obtain ⟨b, hb⟩ := MatrixFactorization.SharedTensorSanity.exists_basis (C := C) (S := S) bM bN
  let b' := (bM.baseChange S).tensorProduct (bN.baseChange S)
  let e := b'.equiv b (Equiv.refl _)
  have he : ∀ i j, e (((1 : S) ⊗ₜ[A] bM i) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] bN j)) =
      CompletedTensor.tmul 1 (bM i) (bN j) := by
    intro i j
    rw [← hb i j, ← Module.Basis.baseChange_apply (S := S) (b := bM) (i := i),
      ← Module.Basis.baseChange_apply (S := S) (b := bN) (i := j),
      ← Module.Basis.tensorProduct_apply]
    exact Module.Basis.equiv_apply _ _ _ _
  refine ⟨e, fun m => ?_⟩
  induction bM.mem_span m using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro n
    induction bN.mem_span n using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact he i j
    | zero =>
      simp only [TensorProduct.tmul_zero, map_zero]
      exact (MatrixFactorization.SharedTensorSanity.tmul_zero_right _ _).symm
    | add y y' _ _ hy hy' =>
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, hy, hy',
        CompletedTensor.tmul_add_right]
    | smul r y _ hy =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[B] y),
        TensorProduct.tmul_smul, map_smul, hy, CompletedTensor.tmul_smul_right]
  | zero =>
    intro n
    simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
    exact (MatrixFactorization.SharedTensorSanity.tmul_zero_mid _ _).symm
  | add x x' _ _ hx hx' =>
    intro n
    rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hx',
      CompletedTensor.tmul_add_mid]
  | smul r x _ hx =>
    intro n
    rw [TensorProduct.tmul_smul, ← algebraMap_smul S r ((1 : S) ⊗ₜ[A] x),
      ← TensorProduct.smul_tmul', map_smul, hx, CompletedTensor.tmul_smul_mid]

/-- The isomorphisms with completed tensor products are natural in both modules. -/
theorem completedTensor_map_comm {M M' : ModuleCat.{0} A} {N N' : ModuleCat.{0} B}
    (φ : M →ₗ[A] M') (ψ : N →ₗ[B] N')
    (e : (S ⊗[A] M) ⊗[S] (S ⊗[B] N) ≃ₗ[S] CompletedTensor C A B S M N)
    (e' : (S ⊗[A] M') ⊗[S] (S ⊗[B] N') ≃ₗ[S] CompletedTensor C A B S M' N')
    (he : ∀ m n, e (((1 : S) ⊗ₜ[A] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] n)) = CompletedTensor.tmul 1 m n)
    (he' : ∀ m n, e' (((1 : S) ⊗ₜ[A] m) ⊗ₜ[S] ((1 : S) ⊗ₜ[B] n)) = CompletedTensor.tmul 1 m n)
    (x : (S ⊗[A] M) ⊗[S] (S ⊗[B] N)) :
    e' (TensorProduct.map (φ.baseChange S) (ψ.baseChange S) x) =
      CompletedTensor.map C A B S φ ψ (e x) := by
  have h : e'.toLinearMap ∘ₗ TensorProduct.map (φ.baseChange S) (ψ.baseChange S) =
      CompletedTensor.map C A B S φ ψ ∘ₗ e.toLinearMap := by
    refine TensorProduct.ext' fun p q => ?_
    induction p using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
    | tmul s m =>
      induction q using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add q q' hq hq' => simp only [TensorProduct.tmul_add, map_add, hq, hq']
      | tmul s' n =>
        have hm : ∀ {P : Type} [AddCommGroup P] [Module A P] (m : P),
            s ⊗ₜ[A] m = s • ((1 : S) ⊗ₜ[A] m) := fun m => by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have hn : ∀ {P : Type} [AddCommGroup P] [Module B P] (n : P),
            s' ⊗ₜ[B] n = s' • ((1 : S) ⊗ₜ[B] n) := fun n => by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
          LinearMap.baseChange_tmul]
        rw [hm (φ m), hn (ψ n), hm m, hn n, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
          map_smul, map_smul, map_smul, he, he', CompletedTensor.map_tmul]
  exact LinearMap.congr_fun h x

/-- The algebra structure of `K⟦x, y, z⟧` over `K⟦x, y⟧` used here. -/
@[instance_reducible]
def algebraLeft (K X Y Z : Type) [CommRing K] :
    Algebra (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries ((X ⊕ Y) ⊕ Z) K) :=
  (inclLeft K X Y Z).toAlgebra

/-- The algebra structure of `K⟦x, y, z⟧` over `K⟦y, z⟧` used here. -/
@[instance_reducible]
def algebraRight (K X Y Z : Type) [CommRing K] :
    Algebra (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries ((X ⊕ Y) ⊕ Z) K) :=
  (inclRight K X Y Z).toAlgebra

/-- The algebra structure of `K⟦x, y, z⟧` over `K⟦y⟧` used here. -/
@[instance_reducible]
def algebraMiddle (K X Y Z : Type) [CommRing K] :
    Algebra (MvPowerSeries Y K) (MvPowerSeries ((X ⊕ Y) ⊕ Z) K) :=
  ((inclLeft K X Y Z).comp
    (MvPowerSeries.rename (.inr : Y ↪ X ⊕ Y)).toRingHom).toAlgebra

attribute [local instance] algebraSharedLeft algebraSharedRight algebraLeft algebraRight
  algebraMiddle

/-- `K⟦y⟧ → K⟦x, y⟧ → K⟦x, y, z⟧` is the structure map. -/
theorem isScalarTower_left (K X Y Z : Type) [CommRing K] : IsScalarTower (MvPowerSeries Y K)
    (MvPowerSeries (X ⊕ Y) K) (MvPowerSeries ((X ⊕ Y) ⊕ Z) K) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `K⟦y⟧ → K⟦y, z⟧ → K⟦x, y, z⟧` is the structure map. -/
theorem isScalarTower_right (K X Y Z : Type) [CommRing K] : IsScalarTower (MvPowerSeries Y K)
    (MvPowerSeries (Y ⊕ Z) K) (MvPowerSeries ((X ⊕ Y) ⊕ Z) K) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change MvPowerSeries.rename _ (MvPowerSeries.rename _ c) =
      MvPowerSeries.rename _ (MvPowerSeries.rename _ c)
    rw [MvPowerSeries.rename_rename, MvPowerSeries.rename_rename]
    rfl

attribute [local instance] isScalarTower_left isScalarTower_right

/-- The tensor product of the two base changes is the completed tensor product
`Duplex.completedTensor` over `K⟦x, y, z⟧`, which
`MatrixFactorization.HomotopyCategory.tensorShared` restricts to `K⟦x, z⟧`. -/
theorem sharedProduct_iso_completedTensor {K X Y Z : Type} [CommRing K]
    (w₁ : MvPowerSeries X K) (w₂ : MvPowerSeries Y K) (w₃ : MvPowerSeries Z K)
    (P : MatrixFactorization.{0} (MvPowerSeries (X ⊕ Y) K)
      (MvPowerSeries.rename (.inl : X ↪ X ⊕ Y) w₁ - MvPowerSeries.rename (.inr : Y ↪ X ⊕ Y) w₂))
    (Q : MatrixFactorization.{0} (MvPowerSeries (Y ⊕ Z) K)
      (MvPowerSeries.rename (.inl : Y ↪ Y ⊕ Z) w₂ - MvPowerSeries.rename (.inr : Z ↪ Y ⊕ Z) w₃)) :
    Nonempty ((sharedProduct w₁ w₂ w₃ P Q) ≅
      Duplex.completedTensor (MvPowerSeries Y K) (RingHom.id _) P.obj Q.obj
        (inclLeft_add_inclRight w₁ w₂ w₃)) := by
  have := P.property.1
  have := P.property.2
  have := Q.property.1
  have := Q.property.2
  let S := MvPowerSeries ((X ⊕ Y) ⊕ Z) K
  obtain ⟨e₀₀, h₀₀⟩ := exists_linearEquiv_completedTensor (C := MvPowerSeries Y K) (S := S)
    P.obj.X₀ Q.obj.X₀
  obtain ⟨e₁₁, h₁₁⟩ := exists_linearEquiv_completedTensor (C := MvPowerSeries Y K) (S := S)
    P.obj.X₁ Q.obj.X₁
  obtain ⟨e₀₁, h₀₁⟩ := exists_linearEquiv_completedTensor (C := MvPowerSeries Y K) (S := S)
    P.obj.X₀ Q.obj.X₁
  obtain ⟨e₁₀, h₁₀⟩ := exists_linearEquiv_completedTensor (C := MvPowerSeries Y K) (S := S)
    P.obj.X₁ Q.obj.X₀
  let F₀ := e₀₀.prodCongr e₁₁
  let F₁ := e₀₁.prodCongr e₁₀
  let L := (sharedProduct w₁ w₂ w₃ P Q)
  let R := Duplex.completedTensor (MvPowerSeries Y K) (RingHom.id S) P.obj Q.obj
    (inclLeft_add_inclRight w₁ w₂ w₃)
  let G₀ : L.X₀ →ₗ[S] R.X₀ :=
    { toFun := fun x => F₀ x, map_add' := F₀.map_add, map_smul' := F₀.map_smul }
  let G₁ : L.X₁ →ₗ[S] R.X₁ :=
    { toFun := fun x => F₁ x, map_add' := F₁.map_add, map_smul' := F₁.map_smul }
  let H₀ : R.X₀ →ₗ[S] L.X₀ :=
    { toFun := fun x => F₀.symm x, map_add' := F₀.symm.map_add, map_smul' := F₀.symm.map_smul }
  let H₁ : R.X₁ →ₗ[S] L.X₁ :=
    { toFun := fun x => F₁.symm x, map_add' := F₁.symm.map_add, map_smul' := F₁.symm.map_smul }
  have c₀ : ∀ x, F₁ (L.d₀ x) = R.d₀ (F₀ x) := by
    suffices h : ∀ (p : (S ⊗[MvPowerSeries (X ⊕ Y) K] P.obj.X₀) ⊗[S]
        (S ⊗[MvPowerSeries (Y ⊕ Z) K] Q.obj.X₀))
      (q : (S ⊗[MvPowerSeries (X ⊕ Y) K] P.obj.X₁) ⊗[S]
        (S ⊗[MvPowerSeries (Y ⊕ Z) K] Q.obj.X₁)),
      (e₀₁ (TensorProduct.map LinearMap.id (Q.obj.d₀.baseChange S) p +
        TensorProduct.map (P.obj.d₁.baseChange S) LinearMap.id q),
      e₁₀ (TensorProduct.map (P.obj.d₀.baseChange S) LinearMap.id p +
        -TensorProduct.map LinearMap.id (Q.obj.d₁.baseChange S) q)) =
      tensorD₀ (C := MvPowerSeries Y K) (S := S) P.obj Q.obj (e₀₀ p, e₁₁ q) from
      fun x => h x.1 x.2
    intro p q
    simp only [← LinearMap.baseChange_id, map_add, tensorD₀, LinearMap.coprod_apply,
      LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, LinearMap.neg_apply,
      completedTensor_map_comm _ _ e₀₀ e₀₁ h₀₀ h₀₁, completedTensor_map_comm _ _ e₁₁ e₀₁ h₁₁ h₀₁,
      completedTensor_map_comm _ _ e₀₀ e₁₀ h₀₀ h₁₀]
    refine Prod.ext rfl (congrArg (HAdd.hAdd _) ?_)
    exact (map_neg e₁₀.toAddEquiv _).trans
      (congrArg Neg.neg (completedTensor_map_comm _ _ e₁₁ e₁₀ h₁₁ h₁₀ q))
  have c₁ : ∀ x, F₀ (L.d₁ x) = R.d₁ (F₁ x) := by
    suffices h : ∀ (p : (S ⊗[MvPowerSeries (X ⊕ Y) K] P.obj.X₀) ⊗[S]
        (S ⊗[MvPowerSeries (Y ⊕ Z) K] Q.obj.X₁))
      (q : (S ⊗[MvPowerSeries (X ⊕ Y) K] P.obj.X₁) ⊗[S]
        (S ⊗[MvPowerSeries (Y ⊕ Z) K] Q.obj.X₀)),
      (e₀₀ (TensorProduct.map LinearMap.id (Q.obj.d₁.baseChange S) p +
        TensorProduct.map (P.obj.d₁.baseChange S) LinearMap.id q),
      e₁₁ (TensorProduct.map (P.obj.d₀.baseChange S) LinearMap.id p +
        -TensorProduct.map LinearMap.id (Q.obj.d₀.baseChange S) q)) =
      tensorD₁ (C := MvPowerSeries Y K) (S := S) P.obj Q.obj (e₀₁ p, e₁₀ q) from
      fun x => h x.1 x.2
    intro p q
    simp only [← LinearMap.baseChange_id, map_add, tensorD₁, LinearMap.coprod_apply,
      LinearMap.prod_apply, Function.prod_apply, Prod.mk_add_mk, LinearMap.neg_apply,
      completedTensor_map_comm _ _ e₀₁ e₀₀ h₀₁ h₀₀, completedTensor_map_comm _ _ e₁₀ e₀₀ h₁₀ h₀₀,
      completedTensor_map_comm _ _ e₀₁ e₁₁ h₀₁ h₁₁]
    refine Prod.ext rfl (congrArg (HAdd.hAdd _) ?_)
    exact (map_neg e₁₁.toAddEquiv _).trans
      (congrArg Neg.neg (completedTensor_map_comm _ _ e₁₀ e₁₁ h₁₀ h₁₁ q))
  refine ⟨{ hom := ⟨G₀, G₁, LinearMap.ext c₀, LinearMap.ext c₁⟩
            inv := ⟨H₀, H₁, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
            hom_inv_id := Duplex.Hom.ext (LinearMap.ext F₀.symm_apply_apply)
              (LinearMap.ext F₁.symm_apply_apply)
            inv_hom_id := Duplex.Hom.ext (LinearMap.ext F₀.apply_symm_apply)
              (LinearMap.ext F₁.apply_symm_apply) }⟩
  · change F₁.symm (R.d₀ x) = L.d₀ (F₀.symm x)
    exact (F₁.symm_apply_eq).2 ((c₀ (F₀.symm x)).trans
      (congrArg R.d₀ (F₀.apply_symm_apply x))).symm
  · change F₀.symm (R.d₁ x) = L.d₁ (F₁.symm x)
    exact (F₀.symm_apply_eq).2 ((c₁ (F₁.symm x)).trans
      (congrArg R.d₁ (F₁.apply_symm_apply x))).symm

end Comparison

end

end MatrixFactorization.BaseChangeSanity
