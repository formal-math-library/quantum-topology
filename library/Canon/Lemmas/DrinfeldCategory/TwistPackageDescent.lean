import Canon.Lemmas.DrinfeldCategory.BaseChange
import Canon.Lemmas.Lie.RationalForm.Main
import Canon.Lemmas.Lie.Split.SmallModel

/-!
# The twist package over a commutative `ℚ`-algebra from the twist packages over `ℚ`

Let `k` be a nontrivial commutative `ℚ`-algebra and `g` a Lie algebra over `k`, finite and free
as a module, with Chevalley generators for a Cartan datum and a nondegenerate symmetric
invariant form `B`.  The rational form `g₀` of `g` is a finite-dimensional Lie algebra over `ℚ`
with `g = k ⊗ g₀`; it has a model in the lowest universe.  A twist package of `U_h(𝔤)` over `ℚ`
for that model is carried to a twist package over `k` for `g` by base change.

## Main statements

* `QuantumGroup.UhB.exists_isTwistPackage_of_isUnit`: if every finite-dimensional Lie algebra
  over `ℚ` in the lowest universe, with Chevalley generators for the Cartan datum and a
  nondegenerate symmetric invariant form normalised by `B' (h i) (h i) d i = 1`, has a twist
  package at the parameter `-1`, then `g` has a twist package at the parameter `-c` for every
  form `B` with `B (h i) (h i) (c d i) = 1`, `c` a unit.
-/

open PowerSeries
open scoped TensorProduct

universe u v

namespace QuantumGroup.UhB

/-- **Descent of the twist package to the rational numbers.**  Let `k` be a nontrivial
commutative `ℚ`-algebra, `g` a Lie algebra over `k`, finite and free as a module, with Chevalley
generators `b` for the Cartan datum `C` and a nondegenerate symmetric invariant form `B` with
`B (h i) (h i) (c d i) = 1` for a unit `c`.  If every finite-dimensional Lie algebra over `ℚ`
in the lowest universe with such generators and such a form for `c = 1` has a twist package of
`U_h(𝔤)` at the parameter `-1` for the Casimir tensor of its form, whose isomorphism has on the
generators `Eᵢ`, `Fᵢ`, `Hᵢ` the constant terms `eᵢ`, `fᵢ`, `hᵢ`, then `g` has such a twist
package of `U_h(𝔤)` over `k` at the parameter `-c` for the Casimir tensor of `B`. -/
theorem exists_isTwistPackage_of_isUnit {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k]
    {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {g : Type v} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Free k g]
    {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) {c : k} (hcu : IsUnit c)
    (hc : ∀ i, B (b.h i) (b.h i) * (c * C.d i) = 1) (w : List I)
    (hfield : ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
      {H' : LieSubalgebra ℚ L} (b' : LieAlgebra.Basis I H'),
      (∀ i j, b'.A i j = C.cartan j i) → ∀ B' : LinearMap.BilinForm ℚ L,
      Function.Bijective B' → B'.IsSymm → B'.lieInvariant L →
      (∀ i, B' (b'.h i) (b'.h i) * (1 * C.d i) = 1) →
      ∃ (F : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ L))ˣ)
        (ψ : UhB ℚ C (PowerSeries.C (-1)) ≃ₐ[ℚ⟦X⟧]
          Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ L)),
        IsTwistPackage ℚ C (PowerSeries.C (-1)) L (LieAlgebra.casimirTensor B') w F ψ ∧
        (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
            (ψ (UhB.E ℚ C (PowerSeries.C (-1)) i))) = UniversalEnvelopingAlgebra.ι ℚ (b'.e i)) ∧
        (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
            (ψ (UhB.F ℚ C (PowerSeries.C (-1)) i))) = UniversalEnvelopingAlgebra.ι ℚ (b'.f i)) ∧
        ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
            (ψ (UhB.H ℚ C (PowerSeries.C (-1)) i))) = UniversalEnvelopingAlgebra.ι ℚ (b'.h i)) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : UhB k C (PowerSeries.C (-c)) ≃ₐ[k⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C (PowerSeries.C (-c)) g (LieAlgebra.casimirTensor B) w F ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.E k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.e i)) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.F k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.f i)) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.H k C (PowerSeries.C (-c)) i))) = UniversalEnvelopingAlgebra.ι k (b.h i) := by
  -- the structure of a Lie algebra over `ℚ` on `g`
  let _ : Module ℚ g := Module.compHom g (algebraMap ℚ k)
  have : IsScalarTower ℚ k g := ⟨fun a r x => by
    rw [Algebra.smul_def (A := k) a r, mul_smul]
    rfl⟩
  let _ : LieAlgebra ℚ g :=
    { lie_smul := fun r x y => lie_smul (algebraMap ℚ k r) x y }
  have hB' : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx =>
    hB.injective (by rw [map_zero]; exact LinearMap.ext hx)
  -- the rational form, its basis and its form
  have := b.finite_ratForm B hB' hinv
  obtain ⟨n, v, v', hv⟩ := b.exists_basis_ratForm B hB' hinv
  have hd : ∀ i, (C.d i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  have hq : ∀ i, c * B (b.h i) (b.h i) = algebraMap ℚ k (1 / (C.d i : ℚ)) := by
    intro i
    have h1 : algebraMap ℚ k (1 / (C.d i : ℚ)) * (C.d i : k) = 1 := by
      rw [← map_natCast (algebraMap ℚ k) (C.d i), ← map_mul, one_div, inv_mul_cancel₀ (hd i),
        map_one]
    have h2 : c * B (b.h i) (b.h i) * (C.d i : k) = 1 := by
      rw [← hc i]
      ring
    calc c * B (b.h i) (b.h i)
        = c * B (b.h i) (b.h i) * (algebraMap ℚ k (1 / (C.d i : ℚ)) * (C.d i : k)) := by
          rw [h1, mul_one]
      _ = c * B (b.h i) (b.h i) * (C.d i : k) * algebraMap ℚ k (1 / (C.d i : ℚ)) := by ring
      _ = algebraMap ℚ k (1 / (C.d i : ℚ)) := by rw [h2, one_mul]
  obtain ⟨B₀, hB₀, hB₀symm, hB₀inv, hB₀bij, hB₀h⟩ :=
    b.exists_bilinForm_ratForm B hB' hsymm hinv c hcu (fun i => 1 / (C.d i : ℚ)) hq
  -- a model of the rational form in the lowest universe
  obtain ⟨L', _, _, e, H', b', hA, hh, he, hf⟩ := b.ratBasis.exists_lieEquiv_small
  have : Module.Finite ℚ L' := Module.Finite.equiv e.symm.toLinearEquiv
  let B' : LinearMap.BilinForm ℚ L' :=
    B₀.compl₁₂ (e : L' →ₗ[ℚ] b.ratForm) (e : L' →ₗ[ℚ] b.ratForm)
  have hB'app : ∀ x y, B' x y = B₀ (e x) (e y) := fun x y => rfl
  have hB'bij : Function.Bijective B' := by
    have h : (B' : L' → Module.Dual ℚ L') =
        e.toLinearEquiv.dualMap ∘ B₀ ∘ e := rfl
    rw [h]
    exact e.toLinearEquiv.dualMap.bijective.comp (hB₀bij.comp e.bijective)
  obtain ⟨F₀, ψ₀, h₀, hE₀, hF₀, hH₀⟩ := hfield L' b' (fun i j => by rw [hA]; exact hb i j) B' hB'bij
    ⟨fun x y => hB₀symm.eq (e x) (e y)⟩
    (fun x y z => by rw [hB'app, hB'app, LieEquiv.map_lie, LieEquiv.map_lie]; exact hB₀inv _ _ _)
    (fun i => by
      rw [hB'app, hh, hB₀h, one_mul, one_div, inv_mul_cancel₀ (hd i)])
  -- base change
  obtain ⟨ψ, hψ, hE, hF, hH⟩ :=
    h₀.baseChange_casimirTensor C (b.ratFormIncl.comp (e : L' →ₗ[ℚ] b.ratForm))
    (fun x y => by
      change b.ratFormIncl (e ⁅x, y⁆) = ⁅b.ratFormIncl (e x), b.ratFormIncl (e y)⁆
      rw [LieEquiv.map_lie, b.ratFormIncl_lie])
    (v.map e.symm.toLinearEquiv) v'
    (fun i => by
      change b.ratFormIncl (e (e.symm (v i))) = v' i
      rw [LieEquiv.apply_symm_apply, hv i]
      rfl) hcu B' B hB'bij hB (fun x y => hB₀ (e x) (e y)) w
  refine ⟨_, ψ, hψ, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hE i, hE₀ i, UniversalEnvelopingAlgebra.mapSemilinear_ι]
    change UniversalEnvelopingAlgebra.ι k (b.ratFormIncl (e (b'.e i))) = _
    rw [he i]
    rfl
  · rw [hF i, hF₀ i, UniversalEnvelopingAlgebra.mapSemilinear_ι]
    change UniversalEnvelopingAlgebra.ι k (b.ratFormIncl (e (b'.f i))) = _
    rw [hf i]
    rfl
  · rw [hH i, hH₀ i, UniversalEnvelopingAlgebra.mapSemilinear_ι]
    change UniversalEnvelopingAlgebra.ι k (b.ratFormIncl (e (b'.h i))) = _
    rw [hh i]
    rfl

end QuantumGroup.UhB
