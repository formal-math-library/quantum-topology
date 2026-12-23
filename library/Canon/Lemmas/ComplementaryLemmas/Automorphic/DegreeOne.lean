import Canon.NumberTheory.Automorphic.CuspidalCohomology

/-!
# Classes of degree one in the cohomology of a `(𝔤, K)`-action

A `1`-cochain `f` of a `(𝔤, K)`-action on `M` is a real linear map `𝔤 → M`. It defines a nonzero
class in `H¹(𝔤, K; M)` exactly if it vanishes on `𝔨`, is equivariant under `K`, satisfies
`f([X, Y]) = X f(Y) - Y f(X)`, and is not `X ↦ X m` for a vector `m` fixed by `K` and killed by `𝔨`.

## Main results

* `ComplementaryLemmas.isNonzeroClass_one`: the criterion.
-/

open LieModule.Cohomology

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K]
  {Ad : K →* Module.End ℝ 𝔤} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The criterion for a `1`-cochain to define a nonzero class of a `(𝔤, K)`-action. -/
theorem isNonzeroClass_one (a : GKAction 𝔤 K Ad M) (𝔨 : LieSubalgebra ℝ 𝔤)
    (f : 𝔤 [⋀^Fin 1]→ₗ[ℝ] M) (L : 𝔤 → M) (hL : ∀ X, f ![X] = L X) (h𝔨 : ∀ X ∈ 𝔨, L X = 0)
    (hK : ∀ k X, L (Ad k X) = a.rep k (L X))
    (hd : ∀ X Y, L ⁅X, Y⁆ = a.lie X (L Y) - a.lie Y (L X))
    (hne : ∀ m : M, ∃ X, L X ≠ a.lie X m) : a.IsNonzeroClass 𝔨 1 f := by
  let := a.lieRingModule
  have := LieModule.compLieHom M a.lieHom
  have hv : ∀ z : Fin 1 → 𝔤, z = ![z 0] := fun z => funext fun i => by fin_cases i; rfl
  have hf : ∀ z, f z = L (z 0) := fun z => by rw [← hL, ← hv]
  refine ⟨Submodule.mem_inf.2 ⟨⟨⟨fun z i hz => ?_, fun X hX z => ?_⟩, fun k z => ?_⟩, ?_⟩,
    fun h => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [hf, h𝔨 _ hz]
  · have h : a.lie (z 0) (L X) = 0 := by rw [h𝔨 X hX, map_zero]
    rw [Fin.sum_univ_one, hf, hf, Function.update_self, hd, h, sub_zero]
    rfl
  · rw [hf, hf, hK]
    rfl
  · rw [LinearMap.mem_ker]
    ext z
    have h : a.lie (z 0) (L (z 1)) + -a.lie (z 1) (L (z 0)) + -L ⁅z 0, z 1⁆ = 0 := by
      rw [hd, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self]
    simpa [differential, differentialAction, differentialBracket,
      AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, Fin.removeNth, hf] using! h
  · obtain ⟨g, -, hg⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 (Submodule.mem_inf.1 h).2)
    obtain ⟨X, hX⟩ := hne (g ![])
    have h1 : ⁅X, g ![]⁆ = L X := by
      simpa [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply, hf] using
        congrArg (fun F => F ![X]) hg
    exact hX h1.symm

/-- The criterion for `X ↦ η(X) (φ ⊗ 1)` with trivial coefficients, `η` a complex-valued linear
form on `𝔤` and `φ ∈ M`. -/
theorem isNonzeroClass_one_trivial (a : GKAction 𝔤 K Ad M) (b : GKAction 𝔤 K Ad ℂ)
    (hbl : ∀ X, b.lie X = 0) (hbr : ∀ k, b.rep k = 1) (𝔨 : LieSubalgebra ℝ 𝔤) (η : 𝔤 → ℂ) (φ : M)
    (f : 𝔤 [⋀^Fin 1]→ₗ[ℝ] TensorProduct ℂ M ℂ) (hf : ∀ X, f ![X] = η X • φ ⊗ₜ[ℂ] (1 : ℂ))
    (h𝔨 : ∀ X ∈ 𝔨, η X = 0) (hK : ∀ k X, η (Ad k X) • φ = η X • a.rep k φ)
    (hd : ∀ X Y, η ⁅X, Y⁆ • φ = η Y • a.lie X φ - η X • a.lie Y φ)
    (hne : ∀ ψ : M, ∃ X, η X • φ ≠ a.lie X ψ) : (a.tensor b).IsNonzeroClass 𝔨 1 f := by
  have hl : ∀ X m, TensorProduct.rid ℂ M ((a.tensor b).lie X m) =
      a.lie X (TensorProduct.rid ℂ M m) := fun X m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul w z => simp [GKAction.tensor, hbl]
    | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add]
  have hr : ∀ k m, TensorProduct.rid ℂ M ((a.tensor b).rep k m) =
      a.rep k (TensorProduct.rid ℂ M m) := fun k m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul w z => simp [GKAction.tensor, hbr]
    | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add, map_add]
  refine isNonzeroClass_one _ 𝔨 f _ hf (fun X hX => by rw [h𝔨 X hX, zero_smul]) (fun k X => ?_)
    (fun X Y => ?_) fun m => ?_
  · refine (TensorProduct.rid ℂ M).injective ?_
    rw [hr]
    simpa using hK k X
  · refine (TensorProduct.rid ℂ M).injective ?_
    rw [map_sub, hl, hl]
    simpa using hd X Y
  · obtain ⟨X, hX⟩ := hne (TensorProduct.rid ℂ M m)
    refine ⟨X, fun h => hX ?_⟩
    rw [← hl, ← h]
    simp

end ComplementaryLemmas
