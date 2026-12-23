import Canon.AlgebraicGeometry.DModule.Crystal.IndFinite
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the pullback along ind-finite maps

`f^! M` is discrete, its part killed by `Jⁿ` is `Hom_A(B / Jⁿ, M)`, it is all of `Hom_A(B, M)` for
nilpotent `J`, and the identity pulls a discrete module back to itself. For the formal line over a
field `k`, the pullback of `k` consists of the delta functions at the origin.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory ChangeOfRings Polynomial

namespace ComplementaryLemmas.formalShriek

variable {A B : CommRingCat.{u}}

/-- Every element of `f^! M` is killed by a power of `J`. -/
theorem exists_smul_eq_zero (f : A ⟶ B) (J : Ideal B) (M : ModuleCat.{u} A)
    (φ : (formalShriek f J).obj M) : ∃ n, ∀ b ∈ J ^ n, b • φ = 0 :=
  (exists_eval_eq_zero φ).imp fun _ hn _ hb => ext fun c => hn _ (Ideal.mul_mem_left _ c hb)

variable {f : A ⟶ B} {J : Ideal B} {M : ModuleCat.{u} A}

/-- An element of `f^! M` is killed by `Jⁿ` if and only if it vanishes on `Jⁿ`, that is, if it comes
from a map `B / Jⁿ → M`. -/
theorem smul_eq_zero_iff (φ : (formalShriek f J).obj M) (n : ℕ) :
    (∀ b ∈ J ^ n, b • φ = 0) ↔ ∀ b ∈ J ^ n, eval φ b = 0 := by
  refine ⟨fun h b hb => ?_, fun h b hb => ext fun c => h _ (Ideal.mul_mem_left _ c hb)⟩
  have h1 : eval (b • φ) 1 = 0 := by rw [h b hb]; rfl
  rwa [eval_smul, one_mul] at h1

/-- For nilpotent `J` the pullback is `Hom_A(B, M)`, as for a finite map of schemes. -/
def isoCoextend (hJ : IsNilpotent J) :
    (formalShriek f J).obj M ≅ (ModuleCat.coextendScalars f.hom).obj M :=
  (LinearEquiv.ofTop (nilpotentHoms f J M) (top_unique fun φ _ => hJ.imp fun n hn b hb => by
    rw [hn] at hb
    exact (congrArg (ModuleCat.CoextendScalars.equiv f.hom M φ) hb).trans (map_zero _))).toModuleIso

/-- The identity pulls a discrete module back to itself. -/
def isoSelf {I : Ideal A} (hM : ∀ m : M, ∃ n, ∀ a ∈ I ^ n, a • m = 0) :
    (formalShriek (𝟙 A) I).obj M ≅ M :=
  LinearEquiv.toModuleIso
    { toFun := fun φ => eval φ 1
      map_add' := fun _ _ => rfl
      map_smul' := fun a (φ : (formalShriek (𝟙 A) I).obj M) => by
        change eval φ (1 * a) = a • eval φ 1
        rw [mul_comm]
        exact eval_mul φ a 1
      invFun := fun m => mk (LinearMap.toSpanSingleton A M m).toAddMonoidHom
        (fun a b => mul_smul a b m) (hM m)
      left_inv := fun (φ : (formalShriek (𝟙 A) I).obj M) => ext fun b => by
        change b • eval φ 1 = eval φ b
        rw [← eval_mul]
        exact congrArg (eval φ) (mul_one b)
      right_inv := fun m => one_smul A m }

/-- The pullback `f^*` of the structure sheaf is the structure sheaf. -/
def extendSelf (f : A ⟶ B) :
    (ModuleCat.extendScalars f.hom).obj (ModuleCat.of A A) ≅ ModuleCat.of B B :=
  letI := f.hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso

/-- The projection map is an isomorphism for the structure sheaf. -/
theorem isIso_project (f : A ⟶ B) (J : Ideal B) (M : ModuleCat.{u} A) :
    IsIso (project f J M (ModuleCat.of A A)) := by
  have h : project f J M (ModuleCat.of A A) = ((formalShriek f J).obj M ◁ (extendSelf f).hom) ≫
      (ρ_ ((formalShriek f J).obj M)).hom ≫ (formalShriek f J).map (ρ_ M).inv := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun φ x => ?_
    obtain ⟨s, rfl⟩ : ∃ s, (extendSelf f).inv s = x :=
      ⟨(extendSelf f).hom x, (extendSelf f).hom_inv_id_apply x⟩
    refine ext fun b => ?_
    change eval φ (b * s) ⊗ₜ[A] (1 : A) = eval φ (b * (f.hom 1 * s)) ⊗ₜ[A] (1 : A)
    rw [map_one, one_mul]
  rw [h]
  infer_instance

section Line

variable (k : Type u) [CommRing k]

/-- The delta functions at the origin of the line: the pullback of `k` to the formal line. -/
abbrev delta : ModuleCat.{u} k[X] :=
  (formalShriek (A := CommRingCat.of k) (B := CommRingCat.of k[X]) (CommRingCat.ofHom C)
    (Ideal.span {X})).obj (ModuleCat.of k k)

variable {k}

/-- Every delta function is a multiple of the coordinate. -/
theorem exists_X_smul_eq (φ : delta k) : ∃ ψ : delta k, (X : k[X]) • ψ = φ := by
  have h (p : k[X]) : divX (p * X) = p := by
    ext n
    rw [coeff_divX, coeff_mul_X]
  refine ⟨mk ((eval φ).comp divX_hom) (fun a p => ?_) ?_, ext fun p => ?_⟩
  · change eval φ (divX (C a * p)) = a • eval φ (divX p)
    rw [divX_C_mul]
    exact eval_mul φ a _
  · obtain ⟨n, hn⟩ := exists_eval_eq_zero φ
    refine ⟨n + 1, fun p hp => hn _ ?_⟩
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp ⊢
    obtain ⟨q, rfl⟩ := hp
    refine ⟨q, ?_⟩
    change divX (X ^ (n + 1) * q) = _
    rw [pow_succ, mul_assoc, X_mul, ← mul_assoc, h]
  · exact congrArg (eval φ) (h p)

theorem eval_zero_apply (b : B) : eval (0 : (formalShriek f J).obj M) b = 0 :=
  rfl

/-- The coordinate kills only the multiples of the evaluation at the origin. -/
theorem X_smul_eq_zero_iff (φ : delta k) :
    (X : k[X]) • φ = 0 ↔ ∀ p : k[X], eval φ p = p.coeff 0 • eval φ 1 := by
  have h (p : k[X]) : eval φ p = eval ((X : k[X]) • φ) (divX p) + p.coeff 0 • eval φ 1 := by
    have h1 : eval φ (C (p.coeff 0) * 1) = p.coeff 0 • eval φ 1 := eval_mul φ (p.coeff 0) 1
    rw [eval_smul, ← h1, ← map_add, mul_one, divX_mul_X_add]
  refine ⟨fun hφ p => ?_, fun hφ => ext fun p => ?_⟩
  · rw [h, hφ, eval_zero_apply, zero_add]
  · rw [eval_smul, eval_zero_apply, hφ]
    exact (congrArg (· • eval φ 1) (coeff_mul_X_zero p)).trans (zero_smul k _)

end Line

end ComplementaryLemmas.formalShriek

end
