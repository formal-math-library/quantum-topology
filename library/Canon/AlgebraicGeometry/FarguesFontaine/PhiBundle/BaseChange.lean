import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle
import Canon.Lemmas.Links2.GroupFunctor.TensorEnd
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Base change of vector bundles on the Fargues–Fontaine curve

A map from a ring `R` with an automorphism to a ring `A` with an automorphism turns every `φ`-module
`M` over `R` into the `φ`-module `A ⊗ M` over `A`. This is a symmetric monoidal functor.
-/

universe w u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas.PhiBundle

variable {E : Type w} [CommRing E] {R A : Type u} [CommRing R] [CommRing A] [Algebra E R]
  [Algebra E A] [Algebra R A] {σ : R ≃ₐ[E] R} {τ : A ≃ₐ[E] A}
  (h : ∀ r : R, τ (algebraMap R A r) = algebraMap R A (σ r))

include h in
/-- The automorphism of `A` is semilinear over that of `R`. -/
theorem algebra_semilinear (r : R) (a : A) : τ.toRingEquiv.toAddEquiv (r • a) =
    σ.toRingEquiv r • τ.toRingEquiv.toAddEquiv a := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (map_mul τ _ _).trans (congrArg (· * τ a) (h r))

/-- The Frobenius of `A ⊗ M`, acting on both factors. -/
def baseChangeFrob (M : PhiBundle σ) : A ⊗[R] M.carrier ≃+ A ⊗[R] M.carrier :=
  semilinearTensor τ.toRingEquiv.toAddEquiv (algebra_semilinear h) M.phi.frob M.phi.frob_smul

@[simp] theorem baseChangeFrob_tmul (M : PhiBundle σ) (a : A) (x : M.carrier) :
    baseChangeFrob h M (a ⊗ₜ x) = τ a ⊗ₜ M.phi.frob x := rfl

theorem baseChangeFrob_smul (M : PhiBundle σ) (a : A) (x : A ⊗[R] M.carrier) :
    baseChangeFrob h M (a • x) = τ a • baseChangeFrob h M x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b x => simp only [smul_tmul', baseChangeFrob_tmul, smul_eq_mul, map_mul]

theorem baseChangeFrob_baseChange {M N : PhiBundle σ} (f : M ⟶ N) (x : A ⊗[R] M.carrier) :
    (Hom.toLinearMap f).baseChange A (baseChangeFrob h M x) =
      baseChangeFrob h N ((Hom.toLinearMap f).baseChange A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x => exact congrArg (τ b ⊗ₜ[R] ·) (f.2 x)

theorem baseChangeFrob_baseMul (M N : PhiBundle σ) (x : A ⊗[R] M.carrier) (y : A ⊗[R] N.carrier) :
    baseChangeFrob h (tensor M N) (baseMul x y) =
      baseMul (baseChangeFrob h M x) (baseChangeFrob h N y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b y =>
      rw [baseMul_tmul, baseChangeFrob_tmul, baseChangeFrob_tmul, baseChangeFrob_tmul,
        baseMul_tmul, map_mul]
      rfl

/-- The **base change** `A ⊗ M` of `φ`-modules. -/
def baseChange : PhiBundle σ ⥤ PhiBundle τ where
  obj M := .of (A ⊗[R] M.carrier)
    { finite := inferInstance
      projective := inferInstance
      frob := baseChangeFrob h M
      frob_smul := baseChangeFrob_smul h M }
  map f := ⟨(Hom.toLinearMap f).baseChange A, baseChangeFrob_baseChange h f⟩
  map_id _ := hom_ext (LinearMap.baseChange_id ..)
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp ..)

instance : (baseChange h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfLinearEquiv (AlgebraTensorModule.rid R A A).symm fun a =>
        congrArg (τ a ⊗ₜ[R] ·) (map_one σ).symm
      μIso := fun M N => isoOfLinearEquiv
        (AlgebraTensorModule.distribBaseChange R A M.carrier N.carrier).symm
        (mem_homs_tensor fun x y => (baseChangeFrob_baseMul h M N x y).symm)
      μIso_hom_natural_left := fun {M _} f N => hom_ext (TensorProduct.ext' fun x y => by
        have h := baseChange_map_baseMul (R := A) (Hom.toLinearMap f)
          (LinearMap.id (M := N.carrier)) x y
        rw [LinearMap.baseChange_id] at h
        exact h.symm)
      μIso_hom_natural_right := fun N f => hom_ext (TensorProduct.ext' fun x y => by
        have h := baseChange_map_baseMul (R := A) (LinearMap.id (M := N.carrier))
          (Hom.toLinearMap f) x y
        rw [LinearMap.baseChange_id] at h
        exact h.symm)
      associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold baseChange_assoc_baseMul)
      left_unitality := fun V => PhiBundle.hom_ext (TensorProduct.ext' fun r y =>
        ((baseChange_lid_baseMul (r ⊗ₜ 1) y).trans
          (by rw [AlgebraTensorModule.rid_tmul, one_smul]; rfl)).symm)
      right_unitality := fun V => PhiBundle.hom_ext (TensorProduct.ext' fun y r =>
        ((baseChange_rid_baseMul y (r ⊗ₜ 1)).trans
          (by rw [AlgebraTensorModule.rid_tmul, one_smul]; rfl)).symm) }

instance : (baseChange h).Braided where
  braided _ _ := hom_ext (TensorProduct.ext' baseChange_comm_baseMul)

instance : (baseChange h).Additive where
  map_add := hom_ext (LinearMap.baseChange_add ..)

instance [IsScalarTower E R A] : (baseChange h).Linear E where
  map_smul f c := hom_ext (hom_ext_one_tmul fun x => by
    change (1 : A) ⊗ₜ[R] (algebraMap E R c • Hom.toLinearMap f x) =
      algebraMap E A c • ((1 : A) ⊗ₜ[R] Hom.toLinearMap f x)
    rw [tmul_smul, IsScalarTower.algebraMap_apply E R A]
    exact (algebraMap_smul A (algebraMap E R c) _).symm)

/-- Base change takes short exact sequences of `φ`-modules to short exact sequences. -/
theorem baseChange_exact {M N P : PhiBundle σ} (f : M ⟶ N) (g : N ⟶ P)
    (hf : Function.Injective (Hom.toLinearMap f))
    (hfg : Function.Exact (Hom.toLinearMap f) (Hom.toLinearMap g))
    (hg : Function.Surjective (Hom.toLinearMap g)) :
    Function.Injective (Hom.toLinearMap ((baseChange h).map f)) ∧
      Function.Exact (Hom.toLinearMap ((baseChange h).map f))
        (Hom.toLinearMap ((baseChange h).map g)) ∧
      Function.Surjective (Hom.toLinearMap ((baseChange h).map g)) :=
  ⟨LinearMap.lTensor_injective_of_exact_of_flat _ hg _ hf hfg A, lTensor_exact A hfg hg,
    LinearMap.lTensor_surjective A hg⟩

end ComplementaryLemmas.PhiBundle
