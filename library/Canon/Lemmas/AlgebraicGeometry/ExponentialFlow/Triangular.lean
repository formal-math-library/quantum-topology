/-
Exponential flows of triangular derivations.
-/
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow

/-!
# The exponential flow of a triangular derivation

A derivation `D` of an algebra `U` with finite basis over a finitely generated algebra `A`, for
which only `U` is a subalgebra closed under the step `D x - h x ∈ S ⇒ x ∈ S`, `h` a constant of
`D` in `A`, has exponentially entire elements only, so it has an exponential flow on the extension
of `U` to the holomorphic functions on the points of `A`.

## Main results

* `ExponentialFlow.exists_exponentialFlow_of_step`: that statement.
-/

noncomputable section

open scoped TensorProduct

namespace ExponentialFlow

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {U : Type*} [Ring U] [Algebra A U] [Algebra ℂ U] [IsScalarTower ℂ A U] [Nontrivial U]
  {J : Type*} [Fintype J]

/-- **The flow of a triangular derivation.** -/
theorem exists_exponentialFlow_of_step (b : Module.Basis J A U) {D : U →ₗ[ℂ] U}
    {δ : A →ₗ[ℂ] A} (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hDδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f))
    (hgen : ∀ S : Subalgebra ℂ U, (∀ (h : A) (x : U), D (algebraMap A U h) = 0 →
      D x - algebraMap A U h * x ∈ S → x ∈ S) → S = ⊤) :
    ∃ (Φ : ℂ → (A →ₐ[ℂ] ℂ) → (A →ₐ[ℂ] ℂ))
      (σ : ℂ → (Algebra.HolomorphicExtension A U ≃ₐ[ℂ] Algebra.HolomorphicExtension A U))
      (D' : Algebra.HolomorphicExtension A U →ₗ[ℂ] Algebra.HolomorphicExtension A U),
      (∀ x y, D' (x * y) = D' x * y + x * D' y) ∧
      (∀ u : U, D' (1 ⊗ₜ[A] u) = 1 ⊗ₜ[A] D u) ∧
      (∀ t x, Algebra.HolomorphicExtension.SeriesSumsTo
          (fun n => (t ^ n / (n.factorial : ℂ)) • (⇑D')^[n] x) (σ t x)) ∧
      (∀ t, Function.Bijective (Φ t)) ∧
      (∀ t (f : Algebra.holomorphicFunctions A), ∃ g : Algebra.holomorphicFunctions A,
        g.1 = f.1 ∘ Φ t ∧ σ t (f ⊗ₜ[A] (1 : U)) = g ⊗ₜ[A] (1 : U)) ∧
      (∀ χ, Φ 0 χ = χ) ∧ (∀ t t' χ, Φ (t + t') χ = Φ t (Φ t' χ)) ∧
      ∀ (g : A) (z : ℂ) χ, HasDerivAt (fun s => Φ s χ g) (Φ z χ (δ g)) z := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ A).FG)
  let a : s → A := Subtype.val
  have ha : Algebra.adjoin ℂ (Set.range a) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs
  have hD1 : D 1 = 0 := by simpa using hD 1 1
  let S : Subalgebra ℂ U :=
    { carrier := {x | IsExpEntire a b D x}
      mul_mem' := fun hx hy => hx.mul ha hD hy
      add_mem' := fun hx hy => hx.add hy
      algebraMap_mem' := fun r => isExpEntire_of_map_eq_zero ha (by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hD1, smul_zero]) }
  have htop : S = ⊤ := hgen S fun h x hh hx =>
    isExpEntire_of_triangular ha hD hh (add_sub_cancel _ _).symm hx
  have : Nonempty J := b.index_nonempty
  obtain ⟨Φ, σ, Dhat, hDhat, hext, -, hbij, h0, hadd, hcomp, -, -, hser, hode, -⟩ :=
    exists_exponentialFlow (b := b) (δ := δ) ha hD hDδ
      (Algebra.adjoin_univ ℂ U) fun x _ => (htop.ge Algebra.mem_top : x ∈ S)
  refine ⟨Φ, σ, Dhat, hDhat, hext, hser, hbij, fun t f => ?_, h0, hadd, hode⟩
  obtain ⟨g, hg, e⟩ := hcomp t f
  exact ⟨g, hg, e⟩

end ExponentialFlow

end
