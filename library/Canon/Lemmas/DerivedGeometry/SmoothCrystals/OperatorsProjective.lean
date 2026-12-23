import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Operators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The operators of finite order form a projective module

If the principal parts of `R` are finite projective, the operators of order at most `n` form a
direct summand of those of order at most `n + 1`, the quotient map between the principal parts
being split, and both are projective. So all the operators of finite order form a projective left
`R`-module: the forgetful functor to modules keeps projective complexes projective.

## Main results

* `exists_retraction_operatorsLE`: the splitting.
* `projective_operators`: projectivity.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The restriction map of principal parts is compatible with the second structure maps. -/
theorem exists_truncation (n : ℕ) :
    ∃ t : PrincipalParts k R (n + 1) →ₐ[R] PrincipalParts k R n,
      Function.Surjective t ∧
        ∀ r, t (PrincipalParts.incl k R (n + 1) r) = PrincipalParts.incl k R n r := by
  have h : Ideal.span (Set.range fun r => PrincipalParts.incl k R n r -
      algebraMap R (PrincipalParts k R n) r) ^ (n + 1 + 1) = ⊥ :=
    le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans
      (PrincipalParts.span_incl_sub_pow (k := k) (R := R) (n := n)).le)
  refine ⟨PrincipalParts.liftAlgebra _ h, fun x => ?_, PrincipalParts.liftAlgebra_incl _ h⟩
  obtain ⟨z, rfl⟩ := PrincipalParts.mk_surjective k R n x
  refine ⟨PrincipalParts.mk k R (n + 1) z, ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [PrincipalParts.mk_tmul, PrincipalParts.mk_tmul, map_mul, AlgHom.commutes,
      PrincipalParts.liftAlgebra_incl]

variable [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The operators of order at most `n` split off from those of order at most `n + 1`. -/
theorem exists_retraction_operatorsLE (n : ℕ) :
    ∃ p : operatorsLE k R R (n + 1) →ₗ[R] operatorsLE k R R n,
      ∀ x, p (Submodule.inclusion (operatorsLE_mono k R R n.le_succ) x) = x := by
  obtain ⟨t, ht, htincl⟩ := exists_truncation (k := k) (R := R) n
  obtain ⟨s, hs⟩ := Module.projective_lifting_property t.toLinearMap LinearMap.id ht
  refine ⟨(operatorEquiv k R R n).toLinearMap ∘ₗ s.dualMap ∘ₗ
    (operatorEquiv k R R (n + 1)).symm.toLinearMap, fun x => ?_⟩
  obtain ⟨φ, rfl⟩ := (operatorEquiv k R R n).surjective x
  have h : (operatorEquiv k R R (n + 1)).symm (Submodule.inclusion
      (operatorsLE_mono k R R n.le_succ) (operatorEquiv k R R n φ)) =
      φ.comp t.toLinearMap := by
    rw [LinearEquiv.symm_apply_eq]
    refine Subtype.ext (LinearMap.ext fun r => ?_)
    simp [htincl]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  refine congrArg _ (LinearMap.ext fun y => ?_)
  exact congrArg φ (DFunLike.congr_fun hs y)

variable [∀ n, Module.Finite R (PrincipalParts k R n)]

/-- The operators of finite order are a projective module. -/
instance projective_operators : Module.Projective R (operators k R R) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  have hD (n : ℕ) : Module.Projective R (operatorsLE k R R n) :=
    Module.Projective.of_equiv (operatorEquiv k R R n)
  let incl (n : ℕ) : operatorsLE k R R n →ₗ[R] operators k R R :=
    Submodule.inclusion (operatorsLE_le k R R n)
  choose p hp using exists_retraction_operatorsLE (k := k) (R := R)
  choose h hh using fun n =>
    Module.projective_lifting_property f (incl n) hf
  let j (n : ℕ) : operatorsLE k R R n →ₗ[R] operatorsLE k R R (n + 1) :=
    Submodule.inclusion (operatorsLE_mono k R R n.le_succ)
  let g : ∀ n, operatorsLE k R R n →ₗ[R] (operators k R R →₀ R) := fun n => Nat.rec (h 0)
    (fun n gn => h (n + 1) + (gn - (h (n + 1)).comp (j n)).comp (p n)) n
  have hg : ∀ n, f.comp (g n) = incl n := by
    intro n
    induction n with
    | zero => exact hh 0
    | succ n ih =>
      change f.comp (h (n + 1) + (g n - (h (n + 1)).comp (j n)).comp (p n)) = incl (n + 1)
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
      rw [← LinearMap.comp_apply f (g n), ih, ← LinearMap.comp_apply f (h (n + 1)),
        ← LinearMap.comp_apply f (h (n + 1)), hh,
        show incl (n + 1) (j n (p n x)) = incl n (p n x) from rfl, sub_self, add_zero]
  have hstep : ∀ n x, g (n + 1) (j n x) = g n x := by
    intro n x
    change (h (n + 1) + (g n - (h (n + 1)).comp (j n)).comp (p n)) (j n x) = g n x
    simp [j, hp]
  have hmono : ∀ m n (hmn : m ≤ n) x,
      g n (Submodule.inclusion (operatorsLE_mono k R R hmn) x) = g m x := by
    intro m n hmn x
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [show Submodule.inclusion (operatorsLE_mono k R R (hmn.trans n.le_succ)) x =
        j n (Submodule.inclusion (operatorsLE_mono k R R hmn) x) from Subtype.ext rfl, hstep, ih]
  choose deg hdeg using fun x : operators k R R => (mem_operators k R R).1 x.2
  let G (x : operators k R R) : (operators k R R →₀ R) := g (deg x) ⟨x.1, hdeg x⟩
  have hG : ∀ (n : ℕ) (x : operators k R R) (hx : x.1 ∈ operatorsLE k R R n),
      G x = g n ⟨x.1, hx⟩ := fun n x hx =>
    ((hmono (deg x) (max (deg x) n) (le_max_left _ _) ⟨x.1, hdeg x⟩).symm.trans
      (hmono n (max (deg x) n) (le_max_right _ _) ⟨x.1, hx⟩))
  refine ⟨{ toFun := G, map_add' := fun x y => ?_, map_smul' := fun a x => ?_ },
    LinearMap.ext fun x => ?_⟩
  · have hx := operatorsLE_mono k R R (le_max_left (deg x) (deg y)) (hdeg x)
    have hy := operatorsLE_mono k R R (le_max_right (deg x) (deg y)) (hdeg y)
    rw [hG (max (deg x) (deg y)) x hx, hG (max (deg x) (deg y)) y hy,
      hG (max (deg x) (deg y)) (x + y) (Submodule.add_mem _ hx hy), ← map_add]
    rfl
  · rw [hG (deg x) (a • x) (Submodule.smul_mem _ a (hdeg x)), RingHom.id_apply, ← map_smul]
    rfl
  · exact DFunLike.congr_fun (hg (deg x)) ⟨x.1, hdeg x⟩

end DerivedGeometry.SmoothCrystals
