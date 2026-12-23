import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Polynomial.Basic


namespace Aliases.RingA

universe u v

open TensorProduct

theorem finiteDimensional_algebra_agreement (k A : Type*) [Field k] [Ring A] [Nontrivial A]
    [Algebra k A] :
    Function.Injective (algebraMap k A) ∧ Set.range (algebraMap k A) ⊆ Subring.center A ∧
      (FiniteDimensional k A ↔ ∃ s : Finset A, Submodule.span k (s : Set A) = ⊤) := by
  refine ⟨(algebraMap k A).injective, ?_, Module.finite_def⟩
  rintro _ ⟨c, rfl⟩
  exact Subring.mem_center_iff.mpr fun x => (Algebra.commutes c x).symm

theorem finiteDimensional_algebra_value :
    FiniteDimensional ℚ (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, a * b ≠ b * a := by
  refine ⟨inferInstance, by simp [Module.finrank_matrix], !![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

theorem algebra_mul_unit_agreement (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A]
    [Module R A] (m : A ⊗[R] A →ₗ[R] A) (η : R →ₗ[R] A) :
    ((m ∘ₗ TensorProduct.map m LinearMap.id =
          m ∘ₗ TensorProduct.map LinearMap.id m ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∧
        m ∘ₗ TensorProduct.map η LinearMap.id = (TensorProduct.lid R A).toLinearMap ∧
        m ∘ₗ TensorProduct.map LinearMap.id η = (TensorProduct.rid R A).toLinearMap) ↔
      ∃ (B : AlgCat.{u} R) (e : A ≃ₗ[R] B),
        e.toLinearMap ∘ₗ m = LinearMap.mul' R B ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap ∧
          e.toLinearMap ∘ₗ η = Algebra.linearMap R B) ∧
      (∀ M : CategoryTheory.Mon (ModuleCat.{u} R),
        LinearMap.mul' R (ModuleCat.monModuleEquivalenceAlgebra.functor.obj M) =
            M.mon.mul.hom ∧
          Algebra.linearMap R (ModuleCat.monModuleEquivalenceAlgebra.functor.obj M) =
            M.mon.one.hom) ∧
      ∀ B : AlgCat.{u} R,
        (ModuleCat.monModuleEquivalenceAlgebra.inverse.obj B).mon.mul.hom = LinearMap.mul' R B ∧
          (ModuleCat.monModuleEquivalenceAlgebra.inverse.obj B).mon.one.hom =
            Algebra.linearMap R B := by
  refine ⟨⟨fun ⟨ha, hl, hr⟩ => ?_, fun ⟨B, e, hm, hη⟩ => ?_⟩,
    fun M => ⟨TensorProduct.ext' fun _ _ => rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · let _ : CategoryTheory.MonObj (ModuleCat.of R A) :=
      { one := ModuleCat.ofHom η
        mul := ModuleCat.ofHom m
        one_mul := ModuleCat.hom_ext hl
        mul_one := ModuleCat.hom_ext hr
        mul_assoc := ModuleCat.hom_ext ha }
    let B := ModuleCat.monModuleEquivalenceAlgebra.functor.obj
      (CategoryTheory.Mon.mk (ModuleCat.of R A))
    let e : A ≃ₗ[R] B :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact ⟨B, e, TensorProduct.ext' fun _ _ => rfl, rfl⟩
  · have hm' : ∀ a b, e (m (a ⊗ₜ b)) = e a * e b := fun a b => by
      simpa using LinearMap.congr_fun hm (a ⊗ₜ b)
    have hη' : ∀ r, e (η r) = algebraMap R B r := fun r => by
      simpa using LinearMap.congr_fun hη r
    refine ⟨TensorProduct.ext_threefold fun x y z => e.injective ?_,
      TensorProduct.ext' fun r x => e.injective ?_, TensorProduct.ext' fun x r => e.injective ?_⟩
    · simp [hm', mul_assoc]
    · simp [hm', hη', Algebra.smul_def]
    · simp [hm', hη', Algebra.smul_def, Algebra.commutes]


theorem algebra_finiteType_agreement {R : Type*} [Ring R] (C : Subring R)
    (hC : C ≤ Subring.center R) :
    letI : CommRing C :=
      { (inferInstance : Ring C) with
        mul_comm := fun a b => Subtype.ext (Subring.mem_center_iff.mp (hC a.2) b).symm }
    letI : Algebra C R :=
      C.subtype.toAlgebra' fun c x => (Subring.mem_center_iff.mp (hC c.2) x).symm
    Function.Injective (algebraMap C R) ∧
      (Algebra.FiniteType C R ↔
        ∃ s : Finset R, Subring.closure ((C : Set R) ∪ (s : Set R)) = ⊤) := by
  let _ : CommRing C :=
    { (inferInstance : Ring C) with
      mul_comm := fun a b => Subtype.ext (Subring.mem_center_iff.mp (hC a.2) b).symm }
  let _ : Algebra C R :=
    C.subtype.toAlgebra' fun c x => (Subring.mem_center_iff.mp (hC c.2) x).symm
  have hr : Set.range (algebraMap C R) = (C : Set R) := Subtype.range_coe
  refine ⟨Subtype.val_injective, ⟨fun h => ?_, fun ⟨s, hs⟩ => ⟨s, ?_⟩⟩⟩
  · obtain ⟨s, hs⟩ := h.out
    refine ⟨s, ?_⟩
    rw [← hr, ← Algebra.adjoin_eq_ring_closure, hs, Algebra.top_toSubring]
  · apply Subalgebra.toSubring_injective
    rw [Algebra.adjoin_eq_ring_closure, hr, hs, Algebra.top_toSubring]

theorem algebra_finiteType_value :
    Algebra.FiniteType ℤ (Polynomial ℤ) ∧ ¬ Module.Finite ℤ (Polynomial ℤ) ∧
      Algebra.FiniteType ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ∃ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b ≠ b * a := by
  refine ⟨inferInstance, Polynomial.not_finite, inferInstance, !![0, 1; 0, 0], !![0, 0; 1, 0],
    ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

open CategoryTheory in
theorem ringedSpace_agreement :
    (∃ E : AlgebraicGeometry.RingedSpace.{v, u} ≃
        Σ X : TopCat.{u}, TopCat.Sheaf CommRingCat.{v} X,
        ∀ X, E X = ⟨X.carrier, ⟨X.presheaf, X.IsSheaf⟩⟩) ∧
      ∃ e : ∀ X Y : AlgebraicGeometry.RingedSpace.{v, u}, (X ⟶ Y) ≃
          Σ f : X.carrier ⟶ Y.carrier,
            (Y.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat f).obj X.presheaf),
        (∀ X Y (f : X ⟶ Y), (e X Y f).1 = f.hom.base) ∧
        (∀ X, e X X (𝟙 X) = ⟨𝟙 X.carrier, 𝟙 X.presheaf⟩) ∧
        ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), e X Z (f ≫ g) =
          ⟨(e X Y f).1 ≫ (e Y Z g).1, (e Y Z g).2 ≫
            (TopCat.Presheaf.pushforward CommRingCat (e Y Z g).1).map (e X Y f).2⟩ := by
  refine ⟨⟨{ toFun := fun X => ⟨X.carrier, X.sheaf⟩
             invFun := fun p => { carrier := p.1, presheaf := p.2.obj, IsSheaf := p.2.property }
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }, fun _ => rfl⟩,
    fun X Y => { toFun := fun f => ⟨f.hom.base, f.hom.c⟩
                 invFun := fun p => CategoryTheory.InducedCategory.homMk ⟨p.1, p.2⟩
                 left_inv := fun _ => rfl
                 right_inv := fun _ => rfl },
    fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem bernoulli_agreement (P : PowerSeries ℚ) :
    P * (PowerSeries.exp ℚ - 1) = PowerSeries.X ↔
      ∀ n : ℕ, PowerSeries.coeff n P = bernoulli n / n.factorial := by
  have hE : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 1) h
    simp at this
  have hB : ∀ n : ℕ, PowerSeries.coeff n (bernoulliPowerSeries ℚ) =
      bernoulli n / n.factorial := by
    intro n
    simp [bernoulliPowerSeries]
  constructor
  · intro h n
    rw [← hB]
    congr 1
    exact mul_right_cancel₀ hE (h.trans (bernoulliPowerSeries_mul_exp_sub_one ℚ).symm)
  · intro h
    have : P = bernoulliPowerSeries ℚ := PowerSeries.ext fun n => (h n).trans (hB n).symm
    rw [this, bernoulliPowerSeries_mul_exp_sub_one]

theorem bernoulli_value :
    bernoulli 1 = -1 / 2 ∧ bernoulli' 1 = 1 / 2 ∧ bernoulli 2 = 1 / 6 := by
  refine ⟨bernoulli_one, bernoulli'_one, ?_⟩
  rw [bernoulli_two]
  norm_num

theorem field_charZero_agreement (K : Type*) [Field K] :
    CharZero K ↔ ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 :=
  ⟨fun _ _ hn => Nat.cast_ne_zero.mpr hn,
    fun h => charZero_of_inj_zero fun n hn => by_contra fun hn' => h n hn' hn⟩

theorem field_charZero_value : CharZero ℚ ∧ ¬ CharZero (ZMod 2) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := (field_charZero_agreement (ZMod 2)).mp h 2 (by decide)
  exact this (by decide)

theorem ideal_isRadical_agreement {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.IsRadical ↔ ∀ (f : R) (n : ℕ), 1 ≤ n → f ^ n ∈ I → f ∈ I := by
  constructor
  · intro h f n _ hf
    exact h ⟨n, hf⟩
  · rintro h f ⟨n, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero] at hn
      rw [(Ideal.eq_top_iff_one I).mpr hn]
      exact Submodule.mem_top
    · exact h f n hpos hn

theorem ideal_isRadical_value : ¬ (Ideal.span {(4 : ℤ)}).IsRadical := by
  rw [ideal_isRadical_agreement]
  intro h
  have := h 2 2 (by norm_num) (Ideal.mem_span_singleton.mpr (by norm_num))
  rw [Ideal.mem_span_singleton] at this
  exact absurd this (by decide)

theorem int_emod_agreement {N : ℤ} (hN : 0 < N) (x r : ℤ) :
    Int.emod x N = r ↔ (0 ≤ r ∧ r < N) ∧ N ∣ x - r := by
  constructor
  · rintro rfl
    exact ⟨⟨Int.emod_nonneg x hN.ne', Int.emod_lt_of_pos x hN⟩,
      Int.modEq_iff_dvd.mp (Int.mod_modEq x N)⟩
  · rintro ⟨⟨h0, hlt⟩, hd⟩
    have hmod : r % N = x % N := (Int.modEq_iff_dvd.mpr hd)
    exact hmod.symm.trans (Int.emod_eq_of_lt h0 hlt)

theorem int_emod_value : Int.emod (-1) 3 = 2 ∧ Int.tmod (-1) 3 = -1 := by decide

end Aliases.RingA
