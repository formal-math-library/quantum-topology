import Mathlib.Algebra.Module.BigOperators
import Mathlib.RingTheory.IsTensorProduct

/-!
# Equivariance along a one-parameter group, in coordinates

Let a module `M` over `R` have the same base change `N` along two maps `a, p : R → B`, as a module
invariant along an action and a projection has on affine charts. Let `ρ : B → R[G]` restrict to a
one-parameter group `G`, written in coordinates, and let `v` differentiate `N` along the group: it
kills the vectors coming by `p` and acts as `E` on those coming by `a`. Then `m ↦ ρ (φ m)` embeds
`M` into `M`-valued functions on `G`, and `E` becomes the differentiation of these.

## Main results

* `IsBaseChange.exists_retraction`: evaluating a base change at a section.
* `IsBaseChange.leftInverse_of_retraction`: two base changes have inverse comparisons at a section.
* `IsBaseChange.exists_injective_of_oneParameter`: the embedding.
-/

open TensorProduct

namespace IsBaseChange

variable {R B M N : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] {ψ : M →ₗ[R] N}
  (hψ : IsBaseChange B ψ)

include hψ

/-- A base change is spanned by the vectors it comes from. -/
theorem induction_smul {P : N → Prop} (n : N) (zero : P 0) (smul : ∀ (b : B) m, P (b • ψ m))
    (add : ∀ x y, P x → P y → P (x + y)) : P n := by
  obtain ⟨z, rfl⟩ := hψ.equiv.surjective n
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul b m => rw [hψ.equiv_tmul]; exact smul b m
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- A linear family of functionals on `B` extends to a base change. -/
theorem exists_coefficients {ι : Type*} (ρ : B →ₗ[R] ι →₀ R) :
    ∃ T : N →+ ι →₀ M, ∀ (b : B) m c, T (b • ψ m) c = ρ b c • m := by
  let μ : B →+ M →+ ι →₀ M := AddMonoidHom.mk'
    (fun b => AddMonoidHom.mk' (fun m => Finsupp.mapRange (· • m) (zero_smul R m) (ρ b))
      fun m m' => Finsupp.ext fun c => by simp [smul_add])
    fun b b' => AddMonoidHom.ext fun m => Finsupp.ext fun c => by simp [add_smul]
  let t : B ⊗[R] M →+ ι →₀ M := TensorProduct.liftAddHom μ fun r b m =>
    Finsupp.ext fun c => by simp [μ, mul_smul, smul_comm r]
  refine ⟨t.comp hψ.equiv.symm.toLinearMap.toAddMonoidHom, fun b m c => ?_⟩
  change t (hψ.equiv.symm (b • ψ m)) c = _
  rw [← hψ.equiv_tmul, LinearEquiv.symm_apply_apply]
  simp [t, μ]

/-- A base change evaluates at a section of `R → B`. -/
theorem exists_retraction (s : B →ₐ[R] R) :
    ∃ f : N →+ M, (∀ m, f (ψ m) = m) ∧ ∀ (b : B) n, f (b • n) = s b • f n := by
  obtain ⟨T, hT⟩ := hψ.exists_coefficients
    ((Finsupp.lsingle () : R →ₗ[R] Unit →₀ R).comp s.toLinearMap)
  let f : N →+ M := (Finsupp.applyAddHom ()).comp T
  have key : ∀ (b : B) m, f (b • ψ m) = s b • m := fun b m => by simp [f, hT]
  refine ⟨f, fun m => ?_, fun b n => ?_⟩
  · simpa using key 1 m
  · induction n using hψ.induction_smul with
    | zero => simp
    | smul b' m => rw [← mul_smul, key, key, map_mul, mul_smul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Two ways of writing a module as a base change give comparison maps at a section which are
inverse to each other. -/
theorem leftInverse_of_retraction (s : B →ₐ[R] R) (φ : M → N) (f g : N →+ M)
    (hfψ : ∀ m, f (ψ m) = m) (hf : ∀ (b : B) n, f (b • n) = s b • f n) (hgφ : ∀ m, g (φ m) = m)
    (hg : ∀ (b : B) n, g (b • n) = s b • g n) :
    Function.LeftInverse (g ∘ ψ) (f ∘ φ) := by
  intro m
  refine Eq.trans ?_ (hgφ m)
  change g (ψ (f (φ m))) = g (φ m)
  induction φ m using hψ.induction_smul with
  | zero => simp
  | smul b x => rw [hf, hfψ, ψ.map_smul, ← algebraMap_smul B (s b), hg, hg, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A module with the same base change along two maps embeds into functions on a one-parameter
group, the element acting along the group becoming the differentiation of functions. -/
theorem exists_injective_of_oneParameter (a : R →+* B) (φ : M →+ N)
    (hφ : ∀ r m, φ (r • m) = a r • φ m) (s : B →ₐ[R] R) (g : N →+ M)
    (hgφ : ∀ m, g (φ m) = m) (hg : ∀ (b : B) n, g (b • n) = s b • g n) {ι : Type*}
    (ρ : B →ₗ[R] ι →₀ R) (ε : ι → R) (hε : ∀ b, (ρ b).sum (fun c r => r * ε c) = s b)
    (v : N →+ N) (δ : B → B) (hv : ∀ (b : B) n, v (b • n) = δ b • n + b • v n)
    (hvψ : ∀ m, v (ψ m) = 0) (E : M → M) (hvφ : ∀ m, v (φ m) = φ (E m)) (w : ι → R) (σ : ι → ι)
    (hδ : ∀ b c, ρ (δ b) c = w c * ρ b (σ c)) :
    ∃ θ : M →+ ι →₀ M, Function.Injective θ ∧
      (∀ r, a r = algebraMap R B r → ∀ m c, θ (r • m) c = r • θ m c) ∧
        ∀ m c, θ (E m) c = w c • θ m (σ c) := by
  obtain ⟨T, hT⟩ := hψ.exists_coefficients ρ
  obtain ⟨f, hfψ, hf⟩ := hψ.exists_retraction s
  refine ⟨T.comp φ, ?_, fun r hr m c => ?_, fun m c => ?_⟩
  · -- evaluation at the unit recovers the comparison of the two base changes
    have hev : ∀ n, f n = (T n).sum fun c x => ε c • x := by
      intro n
      induction n using hψ.induction_smul with
      | zero => simp
      | smul b x =>
        have : T (b • ψ x) = Finsupp.mapRange (· • x) (zero_smul R x) (ρ b) :=
          Finsupp.ext fun c => by rw [hT, Finsupp.mapRange_apply]
        rw [hf, hfψ, this, Finsupp.sum_mapRange_index fun c => smul_zero _, ← hε,
          Finsupp.sum, Finset.sum_smul, Finsupp.sum]
        simp only [mul_smul, smul_comm _ (ε _)]
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy,
          Finsupp.sum_add_index' (fun c => smul_zero _) fun c => smul_add _]
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    have h := hψ.leftInverse_of_retraction s φ f g hfψ hf hgφ hg m
    rw [← h]
    change g (ψ (f (φ m))) = 0
    rw [hev, show T (φ m) = 0 from hm, Finsupp.sum_zero_index, map_zero, map_zero]
  · change T (φ (r • m)) c = r • T (φ m) c
    rw [hφ, hr]
    induction φ m using hψ.induction_smul with
    | zero => simp
    | smul b x =>
      rw [← mul_smul, ← Algebra.smul_def, hT, hT, map_smul, Finsupp.smul_apply, smul_assoc]
    | add x y hx hy => simp only [smul_add, map_add, Finsupp.add_apply, hx, hy]
  · change T (φ (E m)) c = w c • T (φ m) (σ c)
    rw [← hvφ]
    induction φ m using hψ.induction_smul with
    | zero => simp
    | smul b x => rw [hv, hvψ, smul_zero, add_zero, hT, hT, hδ, mul_smul]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, smul_add]

end IsBaseChange
