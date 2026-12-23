import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.RingTheory.Coalgebra.Basic


universe u

namespace Aliases.AlgebraA

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

theorem abstractSimplicialComplex_agreement {V : Type*} [Fintype V] (T : Set (Finset V)) :
    (∃ K : AbstractSimplicialComplex V, K.faces = {s | s ∈ T ∧ s.Nonempty}) ↔
      (∀ s ∈ T, ∀ t, t ⊆ s → t.Nonempty → t ∈ T) ∧ ∀ v : V, {v} ∈ T := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨fun s hs t hts ht => ?_, fun v => ?_⟩
    · by_cases hs' : s.Nonempty
      · have hsK : s ∈ K.faces := hK ▸ ⟨hs, hs'⟩
        have := (K.isRelLowerSet_faces hsK).2 hts ht
        rw [hK] at this
        exact this.1
      · exact absurd (ht.mono hts) hs'
    · have := K.singleton_mem v
      rw [hK] at this
      exact this.1
  · rintro ⟨hclosed, hsing⟩
    refine ⟨{ faces := {s | s ∈ T ∧ s.Nonempty}
              isRelLowerSet_faces := fun s hs => ⟨hs.2, fun t hts ht =>
                ⟨hclosed s hs.1 t hts ht, ht⟩⟩
              singleton_mem := fun v => ⟨hsing v, Finset.singleton_nonempty v⟩ }, rfl⟩

theorem abstractSimplicialComplex_agreement_value :
    (∃ K : AbstractSimplicialComplex (Fin 3),
        K.faces = {s | s ∈ {s : Finset (Fin 3) | s.card ≤ 2} ∧ s.Nonempty}) ∧
      ¬ ∃ K : AbstractSimplicialComplex (Fin 3),
        K.faces = {s | s ∈ {s : Finset (Fin 3) | s.card = 2} ∧ s.Nonempty} := by
  refine ⟨(abstractSimplicialComplex_agreement _).2 ⟨fun s hs t hts _ => ?_, fun v => ?_⟩, ?_⟩
  · exact le_trans (Finset.card_le_card hts) hs
  · simp
  · intro h
    have := ((abstractSimplicialComplex_agreement _).1 h).2 0
    simp at this

theorem commGroup_agreement {G : Type*} (op : G → G → G) :
    (∃ inst : CommGroup G, ∀ a b, inst.mul a b = op a b) ↔
      (∀ a b c, op a (op b c) = op (op a b) c) ∧
      (∃ e, (∀ a, op a e = a ∧ op e a = a) ∧ ∀ a, ∃ a', op a a' = e ∧ op a' a = e) ∧
      ∀ a b, op a b = op b a := by
  constructor
  · rintro ⟨inst, h⟩
    have h' : ∀ a b : G, a * b = op a b := h
    simp only [← h']
    exact ⟨fun a b c => (mul_assoc a b c).symm,
      ⟨1, fun a => ⟨mul_one a, one_mul a⟩, fun a => ⟨a⁻¹, mul_inv_cancel a, inv_mul_cancel a⟩⟩,
      mul_comm⟩
  · rintro ⟨hassoc, ⟨e, he, hinv⟩, hcomm⟩
    choose inv hinv using hinv
    exact ⟨
      { mul := op, mul_assoc := fun a b c => (hassoc a b c).symm, one := e,
        one_mul := fun a => (he a).2, mul_one := fun a => (he a).1, inv := inv,
        inv_mul_cancel := fun a => (hinv a).2, mul_comm := hcomm }, fun _ _ => rfl⟩

theorem addCommGroup_agreement {G : Type*} (op : G → G → G) :
    (∃ inst : AddCommGroup G, ∀ a b, inst.add a b = op a b) ↔
      (∀ a b c, op a (op b c) = op (op a b) c) ∧
      (∃ e, (∀ a, op a e = a ∧ op e a = a) ∧ ∀ a, ∃ a', op a a' = e ∧ op a' a = e) ∧
      ∀ a b, op a b = op b a := by
  constructor
  · rintro ⟨inst, h⟩
    have h' : ∀ a b : G, a + b = op a b := h
    simp only [← h']
    exact ⟨fun a b c => (add_assoc a b c).symm,
      ⟨0, fun a => ⟨add_zero a, zero_add a⟩, fun a => ⟨-a, add_neg_cancel a, neg_add_cancel a⟩⟩,
      add_comm⟩
  · intro h
    obtain ⟨inst, hinst⟩ := (commGroup_agreement op).2 h
    exact ⟨@Additive.addCommGroup G inst, hinst⟩

theorem addCommGroup_agreement_value :
    (∃ inst : AddCommGroup ℤ, ∀ a b, inst.add a b = a + b) ∧
      ¬ ∃ inst : AddCommGroup ℕ, ∀ a b, inst.add a b = a + b := by
  refine ⟨⟨inferInstance, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨-, ⟨e, he, hinv⟩, -⟩ := (addCommGroup_agreement (G := ℕ) (· + ·)).1 h
  have he0 : e = 0 := by have := (he 0).2; simpa using this
  obtain ⟨a', ha', -⟩ := hinv 1
  omega

theorem simplex_agreement {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) :
    ((∃ s : Affine.Simplex ℝ E n, s.points = v) ↔
      LinearIndependent ℝ fun i : {x // x ≠ (0 : Fin (n + 1))} => v i - v 0) ∧
    ∀ s : Affine.Simplex ℝ E n, s.points = v →
      s.closedInterior = convexHull ℝ (Set.range v) ∧
      ∀ C : Set E, Convex ℝ C → Set.range v ⊆ C → s.closedInterior ⊆ C := by
  refine ⟨⟨?_, fun h => ?_⟩, ?_⟩
  · rintro ⟨s, rfl⟩
    simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ _ 0).1 s.independent
  · exact ⟨⟨v, (affineIndependent_iff_linearIndependent_vsub ℝ v 0).2
      (by simpa [vsub_eq_sub] using h)⟩, rfl⟩
  · rintro s rfl
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact ⟨rfl, fun C hC h => convexHull_min h hC⟩

theorem aAlgebra_agreement {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
    [Algebra k A] [Algebra k B] (f : A → B) :
    (∃ φ : A →ₐ[k] B, ⇑φ = f) ↔
      f 1 = 1 ∧ (∀ x y, f (x * y) = f x * f y) ∧ (∀ x y, f (x + y) = f x + f y) ∧
        ∀ (c : k) (x : A), f (c • x) = c • f x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨map_one φ, map_mul φ, map_add φ, map_smul φ⟩
  · rintro ⟨h1, hm, ha, hs⟩
    exact ⟨
      { toFun := f, map_one' := h1, map_mul' := hm, map_add' := ha,
        map_zero' := by simpa using hs 0 0,
        commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one, hs, h1] }, rfl⟩

theorem aAlgebra_agreement_value :
    ∃ φ : Polynomial ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ,
      φ Polynomial.X * !![0, 1; 0, 0] ≠ !![0, 1; 0, 0] * φ Polynomial.X ∧
      ¬ ∃ inst : Algebra (Polynomial ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
        ∀ p, @algebraMap _ _ _ _ inst p = φ p := by
  let E : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  have hne : Polynomial.aeval (R := ℚ) E Polynomial.X * !![0, 1; 0, 0] ≠
      !![0, 1; 0, 0] * Polynomial.aeval (R := ℚ) E Polynomial.X := by
    rw [Polynomial.aeval_X]
    intro h
    have := congrFun (congrFun h 0) 1
    simp [E, Matrix.mul_apply, Fin.sum_univ_two] at this
  refine ⟨Polynomial.aeval E, hne, ?_⟩
  rintro ⟨inst, hinst⟩
  have hc := @Algebra.commutes _ _ _ _ inst Polynomial.X !![0, 1; 0, 0]
  exact hne (by rw [← hinst]; exact hc)

theorem homKAlg_agreement {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (f : R → k) :
    (∃ φ : R →ₐ[k] k, ⇑φ = f) ↔
      f 1 = 1 ∧ (∀ x y, f (x * y) = f x * f y) ∧ (∀ x y, f (x + y) = f x + f y) ∧
        ∀ (c : k) (x : R), f (c • x) = c * f x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨map_one φ, map_mul φ, map_add φ, fun c x => by rw [map_smul, smul_eq_mul]⟩
  · rintro ⟨h1, hm, ha, hs⟩
    exact ⟨
      { toFun := f, map_one' := h1, map_mul' := hm, map_add' := ha,
        map_zero' := by simpa using hs 0 0,
        commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one, hs, h1] }, rfl⟩

theorem mulLeftRight_agreement {R : Type*} [Ring R] :
    (∀ α β γ : R,
      AlgHom.mulLeftRight (Subring.center R) R (α ⊗ₜ MulOpposite.op β) γ = α * γ * β) ∧
    ∀ x y : R ⊗[Subring.center R] Rᵐᵒᵖ, AlgHom.mulLeftRight (Subring.center R) R (x * y) =
      AlgHom.mulLeftRight (Subring.center R) R x * AlgHom.mulLeftRight (Subring.center R) R y :=
  ⟨fun _ _ _ => AlgHom.mulLeftRight_apply _ _ _ _ _, fun x y => map_mul _ x y⟩

theorem bialgebra_agreement {R A : Type*} [CommSemiring R] [Semiring A] [inst : Algebra R A]
    [c : Coalgebra R A] :
    (∃ b : Bialgebra R A, b.toAlgebra = inst ∧ HEq b.toCoalgebra c) ↔
      (CoalgebraStruct.counit (R := R) (1 : A) = 1 ∧
        ∀ a b : A, CoalgebraStruct.counit (R := R) (a * b) =
          CoalgebraStruct.counit a * CoalgebraStruct.counit b) ∧
      (CoalgebraStruct.comul (R := R) (1 : A) = 1 ∧
        ∀ a b : A, CoalgebraStruct.comul (R := R) (a * b) =
          CoalgebraStruct.comul a * CoalgebraStruct.comul b) := by
  constructor
  · rintro ⟨b, rfl, hc⟩
    obtain rfl := eq_of_heq hc.symm
    let := b
    exact ⟨⟨Bialgebra.counit_one, fun a c => Bialgebra.counit_mul a c⟩,
      ⟨Bialgebra.comul_one, fun a c => Bialgebra.comul_mul a c⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨Bialgebra.mk' R A h1 (fun {a b} => h2 a b) h3 (fun {a b} => h4 a b), rfl, HEq.rfl⟩

theorem bialgebra_agreement_value {R G : Type*} [CommRing R] [Monoid G] (g : G) :
    Bialgebra.counitAlgHom R (MonoidAlgebra R G) (MonoidAlgebra.single g 1) = 1 ∧
      Bialgebra.comulAlgHom R (MonoidAlgebra R G) (MonoidAlgebra.single g 1) =
        MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 := by
  constructor <;> simp [Bialgebra.counitAlgHom, Bialgebra.comulAlgHom]

theorem bialgHom_agreement {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] (f : A → B) :
    (∃ φ : A →ₐc[R] B, ⇑φ = f) ↔ (∃ g : A →ₐ[R] B, ⇑g = f) ∧ ∃ h : A →ₗc[R] B, ⇑h = f := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨⟨(φ : A →ₐ[R] B), rfl⟩, ⟨φ.toCoalgHom, rfl⟩⟩
  · rintro ⟨⟨g, rfl⟩, ⟨h, hh⟩⟩
    exact ⟨
      { h with
        map_one' := by show h 1 = 1; rw [hh]; exact map_one g
        map_mul' := fun x y => by show h (x * y) = h x * h y; rw [hh]; exact map_mul g x y }, hh⟩

lemma bimod_laws {k : Type*} [CommRing k] {A B : AlgCat k}
    (N : Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A)
      (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B)) (a a' : A) (b b' : B) (m : N.X) :
    N.actLeft.hom ((1 : A) ⊗ₜ m) = m ∧
    N.actLeft.hom ((a * a') ⊗ₜ m) = N.actLeft.hom (a ⊗ₜ N.actLeft.hom (a' ⊗ₜ m)) ∧
    N.actRight.hom (m ⊗ₜ (1 : B)) = m ∧
    N.actRight.hom (m ⊗ₜ (b * b')) = N.actRight.hom (N.actRight.hom (m ⊗ₜ b) ⊗ₜ b') ∧
    N.actRight.hom (N.actLeft.hom (a ⊗ₜ m) ⊗ₜ b) =
      N.actLeft.hom (a ⊗ₜ N.actRight.hom (m ⊗ₜ b)) := by
  have h1 := congrArg (fun g => g.hom ((1 : k) ⊗ₜ m)) N.one_actLeft
  have h2 := congrArg (fun g => g.hom ((a ⊗ₜ a') ⊗ₜ m)) N.left_assoc
  have h3 := congrArg (fun g => g.hom (m ⊗ₜ (1 : k))) N.actRight_one
  have h4 := congrArg (fun g => g.hom (m ⊗ₜ (b ⊗ₜ b'))) N.right_assoc
  have h5 := congrArg (fun g => g.hom ((a ⊗ₜ m) ⊗ₜ b)) N.middle_assoc
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h1 h2 h3 h4 h5
  refine ⟨?_, h2, ?_, h4, h5⟩
  · have e : (algebraMap k A 1) ⊗ₜ[k] m = (1 : A) ⊗ₜ[k] m := by rw [map_one]
    exact e ▸ h1
  · have e : m ⊗ₜ[k] (algebraMap k B 1) = m ⊗ₜ[k] (1 : B) := by rw [map_one]
    exact e ▸ h3

theorem bimod_oneMorphism_agreement {k : Type u} [CommRing k] (A B : AlgCat k)
    (M : ModuleCat.{u} k) (L : A ⊗[k] M →ₗ[k] M) (R : M ⊗[k] B →ₗ[k] M) :
    letI : Bicategory (Mon (ModuleCat k)) := Bimod.monBicategory
    (∃ (f : @Quiver.Hom (Bicategory.InducedBicategory (Mon (ModuleCat k))
          (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := k)).obj) _ A B)
        (e : f.hom.X ≃ₗ[k] M),
        (∀ (a : A) (m : M), e (f.hom.actLeft.hom (a ⊗ₜ e.symm m)) = L (a ⊗ₜ m)) ∧
        ∀ (m : M) (b : B), e (f.hom.actRight.hom (e.symm m ⊗ₜ b)) = R (m ⊗ₜ b)) ↔
      (∀ m : M, L (1 ⊗ₜ m) = m) ∧
      (∀ (a a' : A) (m : M), L ((a * a') ⊗ₜ m) = L (a ⊗ₜ L (a' ⊗ₜ m))) ∧
      (∀ m : M, R (m ⊗ₜ 1) = m) ∧
      (∀ (m : M) (b b' : B), R (m ⊗ₜ (b * b')) = R (R (m ⊗ₜ b) ⊗ₜ b')) ∧
      ∀ (a : A) (m : M) (b : B), R (L (a ⊗ₜ m) ⊗ₜ b) = L (a ⊗ₜ R (m ⊗ₜ b)) := by
  let _ : Bicategory (Mon (ModuleCat k)) := Bimod.monBicategory
  constructor
  · rintro ⟨f, e, hL, hR⟩
    simp only [← hL, ← hR]
    refine ⟨fun m => ?_, fun a a' m => ?_, fun m => ?_, fun m b b' => ?_, fun a m b => ?_⟩
    · rw [(bimod_laws f.hom 1 1 1 1 _).1, LinearEquiv.apply_symm_apply]
    · erw [e.symm_apply_apply, (bimod_laws f.hom a a' 1 1 _).2.1]
    · rw [(bimod_laws f.hom 1 1 1 1 _).2.2.1, LinearEquiv.apply_symm_apply]
    · erw [e.symm_apply_apply, (bimod_laws f.hom 1 1 b b' _).2.2.2.1]
    · erw [e.symm_apply_apply, e.symm_apply_apply, (bimod_laws f.hom a 1 b 1 _).2.2.2.2]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨Bicategory.InducedBicategory.mkHom
      { X := M
        actLeft := ModuleCat.ofHom L
        actRight := ModuleCat.ofHom R
        one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun c m => by
          change L (algebraMap k A c ⊗ₜ m) = c • m
          rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul', map_smul, h1]
        left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun a a' m => h2 a a' m
        actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun m c => by
          change R (m ⊗ₜ algebraMap k B c) = c • m
          rw [Algebra.algebraMap_eq_smul_one, tmul_smul, map_smul, h3]
        right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun m b b' => h4 m b b'
        middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun a m b => h5 a m b },
      LinearEquiv.refl k M, fun a m => rfl, fun m b => rfl⟩

theorem bimod_oneMorphism_agreement_value {k : Type u} [CommRing k] {A B : AlgCat.{u} k}
    (φ : A →ₐ[k] B) :
    letI : Bicategory (Mon (ModuleCat k)) := Bimod.monBicategory
    ∃ (f : @Quiver.Hom (Bicategory.InducedBicategory (Mon (ModuleCat k))
          (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := k)).obj) _ A B)
        (e : f.hom.X ≃ₗ[k] B),
      (∀ (a : A) (x : B), e (f.hom.actLeft.hom (a ⊗ₜ e.symm x)) = φ a * x) ∧
      ∀ x b : B, e (f.hom.actRight.hom (e.symm x ⊗ₜ b)) = x * b := by
  let _ : Bicategory (Mon (ModuleCat k)) := Bimod.monBicategory
  obtain ⟨f, e, hL, hR⟩ := (bimod_oneMorphism_agreement A B (ModuleCat.of k B)
    (LinearMap.mul' k B ∘ₗ TensorProduct.map φ.toLinearMap LinearMap.id)
    (LinearMap.mul' k B)).2 ⟨fun x => by simp, fun a a' x => by simp [mul_assoc],
      fun x => by simp, fun x b b' => by simp [mul_assoc], fun a x b => by simp [mul_assoc]⟩
  exact ⟨f, e, fun a x => by simpa using hL a x, fun x b => by simpa using hR x b⟩

theorem coalgebra_agreement {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [s : CoalgebraStruct k C] :
    (∃ c : Coalgebra k C, c.toCoalgebraStruct = s) ↔
      (TensorProduct.assoc k C C C ∘ₗ (CoalgebraStruct.comul (R := k)).rTensor C ∘ₗ
          CoalgebraStruct.comul = (CoalgebraStruct.comul (R := k)).lTensor C ∘ₗ
          CoalgebraStruct.comul) ∧
      (TensorProduct.lid k C).toLinearMap ∘ₗ (CoalgebraStruct.counit (R := k)).rTensor C ∘ₗ
          CoalgebraStruct.comul = LinearMap.id ∧
      (TensorProduct.rid k C).toLinearMap ∘ₗ (CoalgebraStruct.counit (R := k)).lTensor C ∘ₗ
          CoalgebraStruct.comul = LinearMap.id := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c.coassoc, LinearMap.ext fun a => ?_, LinearMap.ext fun a => ?_⟩
    · simp [Coalgebra.rTensor_counit_comul]
    · simp [Coalgebra.lTensor_counit_comul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨
      { s with coassoc := h1,
               rTensor_counit_comp_comul := LinearMap.ext fun a => ?_,
               lTensor_counit_comp_comul := LinearMap.ext fun a => ?_ }, rfl⟩
    · have h := LinearMap.congr_fun h2 a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
      rw [← (TensorProduct.lid k C).symm_apply_apply
        ((CoalgebraStruct.counit (R := k)).rTensor C (CoalgebraStruct.comul a)), h]
      simp
    · have h := LinearMap.congr_fun h3 a
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      rw [← (TensorProduct.rid k C).symm_apply_apply
        ((CoalgebraStruct.counit (R := k)).lTensor C (CoalgebraStruct.comul a)), h]
      simp

end Aliases.AlgebraA
