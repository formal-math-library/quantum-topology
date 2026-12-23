import Canon.Lemmas.ComplementaryLemmas.LadicFunctions
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# `ℓ`-adic functions on a constant pro-set

On the constant pro-set of a set `T`, the ring `lim_n colim_a Maps(T, ℤ_ℓ/ℓⁿ)` is the ring of all
functions from `T` to `ℤ_ℓ`. If `T` is finite, the `ℓ`-adic functions are the functions from `T` to
`ℚ_ℓ`.
-/

open CategoryTheory Opposite
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.LadicFunctions

variable (ℓ : ℕ) [Fact ℓ.Prime] (T : Type)

/-- The constant pro-set. -/
abbrev constPro : ℕᵒᵖ ⥤ Type :=
  (Functor.const _).obj T

/-- A function on a constant pro-set is a function on the set. -/
def evalStage (n : ℕ) : StageFunctions ℓ (constPro T) n →+* (T → Residues ℓ n) :=
  DirectLimit.Ring.lift _ _ _ (fun _ => RingHom.id _) fun _ _ _ _ => rfl

theorem evalStage_ofStage (n a : ℕ) (f : T → Residues ℓ n) :
    evalStage ℓ T n (ofStage ℓ (constPro T) n a f) = f :=
  rfl

theorem evalStage_injective (n : ℕ) : Function.Injective (evalStage ℓ T n) := by
  rw [injective_iff_map_eq_zero]
  intro x
  induction x using stage_induction with | _ a f
  intro h
  rw [evalStage_ofStage] at h
  rw [h, map_zero]

theorem evalStage_reduce (n : ℕ) (x : StageFunctions ℓ (constPro T) (n + 1)) (t : T) :
    evalStage ℓ T n (reduce ℓ _ n x) t = residueMap ℓ n (evalStage ℓ T (n + 1) x t) := by
  induction x using stage_induction with | _ a f
  rfl

/-- A function from `T` to `ℤ_ℓ` as the sequence of its reductions. -/
def ofFunction : (T → ℤ_[ℓ]) →ₐ[ℤ_[ℓ]] integral ℓ (constPro T) where
  toFun g := ⟨fun n => ofStage ℓ (constPro T) n 0 fun t => Ideal.Quotient.mk _ (g t), fun _ => rfl⟩
  map_one' := Subtype.ext (funext fun n => map_one (ofStage ℓ (constPro T) n 0))
  map_mul' x y := Subtype.ext (funext fun n => map_mul (ofStage ℓ (constPro T) n 0)
    (fun t => Ideal.Quotient.mk _ (x t)) fun t => Ideal.Quotient.mk _ (y t))
  map_zero' := Subtype.ext (funext fun n => map_zero (ofStage ℓ (constPro T) n 0))
  map_add' x y := Subtype.ext (funext fun n => map_add (ofStage ℓ (constPro T) n 0)
    (fun t => Ideal.Quotient.mk _ (x t)) fun t => Ideal.Quotient.mk _ (y t))
  commutes' r := Subtype.ext (funext fun n => (algebraMap_stage ℓ (constPro T) n r).symm)

theorem evalStage_ofFunction (n : ℕ) (g : T → ℤ_[ℓ]) (t : T) :
    evalStage ℓ T n ((ofFunction ℓ T g).1 n) t = Ideal.Quotient.mk _ (g t) :=
  rfl

theorem bijective_ofFunction : Function.Bijective (ofFunction ℓ T) := by
  have hI (n : ℕ) : IsLocalRing.maximalIdeal ℤ_[ℓ] ^ n • (⊤ : Submodule ℤ_[ℓ] ℤ_[ℓ]) =
      Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro g hg
    funext t
    refine IsHausdorff.haus (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) inferInstance _ fun n => ?_
    rw [hI, SModEq.zero]
    have h := evalStage_ofFunction ℓ T n g t
    rw [hg] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h.symm.trans (congrFun (map_zero (evalStage ℓ T n)) t))
  · intro f
    choose x hx using fun (t : T) (n : ℕ) =>
      Ideal.Quotient.mk_surjective (evalStage ℓ T n (f.1 n) t)
    have hstep (t : T) (n : ℕ) : x t n - x t (n + 1) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
      rw [← Ideal.Quotient.eq, hx, ← f.2 n, evalStage_reduce, ← hx]
      rfl
    have hlim (t : T) : ∃ y, ∀ n, x t n - y ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
      obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) inferInstance
        (f := x t) fun {m n} hmn => by
          rw [hI, SModEq.sub_mem]
          induction n, hmn using Nat.le_induction with
          | base => rw [sub_self]; exact zero_mem _
          | succ n hmn ih =>
            rw [← sub_add_sub_cancel _ (x t n)]
            exact add_mem ih (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hmn)
              (hstep t n))
      exact ⟨y, fun n => SModEq.sub_mem.1 (hI n ▸ hy n)⟩
    choose g hg using hlim
    refine ⟨g, Subtype.ext (funext fun n => evalStage_injective ℓ T n (funext fun t => ?_))⟩
    rw [evalStage_ofFunction, ← hx]
    exact (Ideal.Quotient.eq.2 (hg t n)).symm

/-- On a constant pro-set of a finite set `T`, the `ℓ`-adic functions are the functions from `T` to
`ℚ_ℓ`. -/
def constEquiv [Finite T] : (onProSet ℓ).obj (op (constPro T)) ≃ₐ[ℚ_[ℓ]] (T → ℚ_[ℓ]) :=
  haveI := Fintype.ofFinite T
  haveI := Classical.decEq T
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (AlgEquiv.ofBijective _ (bijective_ofFunction ℓ T)).symm).trans
    (Algebra.TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] T)

theorem constEquiv_tmul [Finite T] (c : ℚ_[ℓ]) (f : T → ℤ_[ℓ]) :
    constEquiv ℓ T (c ⊗ₜ[ℤ_[ℓ]] ofFunction ℓ T f) = fun t => f t • c := by
  have h : (AlgEquiv.ofBijective _ (bijective_ofFunction ℓ T)).symm (ofFunction ℓ T f) = f :=
    (AlgEquiv.ofBijective _ (bijective_ofFunction ℓ T)).symm_apply_apply f
  have := Fintype.ofFinite T
  have := Classical.decEq T
  funext t
  change Algebra.TensorProduct.piScalarRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] T (c ⊗ₜ[ℤ_[ℓ]]
    (AlgEquiv.ofBijective _ (bijective_ofFunction ℓ T)).symm (ofFunction ℓ T f)) t = _
  rw [h, Algebra.TensorProduct.piScalarRight_tmul_apply]

/-- The identification of the `ℓ`-adic functions on a finite set with the functions to `ℚ_ℓ` is
natural. -/
theorem constEquiv_map {T T' : Type} [Finite T] [Finite T'] (g : T ⟶ T')
    (x : (onProSet ℓ).obj (op (constPro T'))) :
    constEquiv ℓ T ((onProSet ℓ).map ((Functor.const ℕᵒᵖ).map g).op x) =
      fun t => constEquiv ℓ T' x (g t) := by
  let φ : ℚ_[ℓ] ⊗[ℤ_[ℓ]] integral ℓ (constPro T') →ₐ[ℚ_[ℓ]] (T → ℚ_[ℓ]) :=
    (constEquiv ℓ T).toAlgHom.comp ((onProSet ℓ).map ((Functor.const ℕᵒᵖ).map g).op).hom
  let ψ : ℚ_[ℓ] ⊗[ℤ_[ℓ]] integral ℓ (constPro T') →ₐ[ℚ_[ℓ]] (T → ℚ_[ℓ]) :=
    (AlgHom.pi fun t => Pi.evalAlgHom ℚ_[ℓ] (fun _ : T' => ℚ_[ℓ]) (g t)).comp
      (constEquiv ℓ T').toAlgHom
  have h : φ = ψ := Algebra.TensorProduct.ext' fun c y => by
    obtain ⟨f, rfl⟩ := (bijective_ofFunction ℓ T').2 y
    exact (constEquiv_tmul ℓ T c fun t => f (g t)).trans
      (funext fun t => (congrFun (constEquiv_tmul ℓ T' c f) (g t)).symm)
  exact DFunLike.congr_fun h x

end ComplementaryLemmas.LadicFunctions
