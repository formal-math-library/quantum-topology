/-
Iterated Hamiltonian reduction at the level of true invariants.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.InvariantTheory.Comodule.StagesTensor

/-!
# Reduction in stages

Let `d` and `e` be commuting Hamiltonian actions of `G` and `K` on `A`, let `U` be the reduction
by `d` with the residual action `T`, and let `f` be an action of `K` on `C`.  A reduction of
`U ⊗ C` by `T ⊗ f` is a quotient of the functions on `A ⊗ C` invariant under `d ⊗ 1` and
`e ⊗ f` by the ideal of both comoment maps.

## Main results

* `HamiltonianAction.exists_surjective_restrict`: a composite is a quotient of the invariants.
* `HamiltonianAction.exists_stage`: reduction in stages.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

namespace TensorProduct

variable {A C S U : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [CommRing S]
  [Algebra ℂ S] [CommRing U] [Algebra ℂ U] {φ : S →ₐ[ℂ] A} {π : S →ₐ[ℂ] U}

/-- Compatible operations on two images of `S` lift compatibly to tensor products. -/
theorem exists_lift_map {f : A →ₐ[ℂ] A} {f' : U →ₐ[ℂ] U}
    (hf : ∀ s, ∃ r, φ r = f (φ s) ∧ π r = f' (π s)) (h : C →ₐ[ℂ] C) (y : S ⊗[ℂ] C) :
    ∃ y', Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y' =
        Algebra.TensorProduct.map f h (Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y) ∧
      Algebra.TensorProduct.map π (AlgHom.id ℂ C) y' =
        Algebra.TensorProduct.map f' h (Algebra.TensorProduct.map π (AlgHom.id ℂ C) y) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add y z hy hz =>
    obtain ⟨y', hy₁, hy₂⟩ := hy
    obtain ⟨z', hz₁, hz₂⟩ := hz
    exact ⟨y' + z', by simp [hy₁, hz₁], by simp [hy₂, hz₂]⟩
  | tmul s c =>
    obtain ⟨r, hr₁, hr₂⟩ := hf s
    exact ⟨r ⊗ₜ h c, by simp [hr₁], by simp [hr₂]⟩

/-- Compatible brackets on two images of `S` lift compatibly to tensor products. -/
theorem exists_lift_bracket {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ U}
    (R : PoissonAlgebra ℂ C)
    (hb : ∀ s s', ∃ r, φ r = P.bracket (φ s) (φ s') ∧ π r = Q.bracket (π s) (π s'))
    (y z : S ⊗[ℂ] C) :
    ∃ w, Algebra.TensorProduct.map φ (AlgHom.id ℂ C) w =
        (P.tensorProduct R).bracket (Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y)
          (Algebra.TensorProduct.map φ (AlgHom.id ℂ C) z) ∧
      Algebra.TensorProduct.map π (AlgHom.id ℂ C) w =
        (Q.tensorProduct R).bracket (Algebra.TensorProduct.map π (AlgHom.id ℂ C) y)
          (Algebra.TensorProduct.map π (AlgHom.id ℂ C) z) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp, by simp⟩
  | add y y' hy hy' =>
    obtain ⟨w, h₁, h₂⟩ := hy
    obtain ⟨w', h₁', h₂'⟩ := hy'
    exact ⟨w + w', by simp [h₁, h₁'], by simp [h₂, h₂']⟩
  | tmul s c =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | add z z' hz hz' =>
      obtain ⟨w, h₁, h₂⟩ := hz
      obtain ⟨w', h₁', h₂'⟩ := hz'
      refine ⟨w + w', ?_, ?_⟩
      · simp only [map_add, h₁, h₁']
      · simp only [map_add, h₂, h₂']
    | tmul s' c' =>
      obtain ⟨r, hr₁, hr₂⟩ := hb s s'
      refine ⟨r ⊗ₜ (c * c') + (s * s') ⊗ₜ R.bracket c c', ?_, ?_⟩
      · simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hr₁]
      · simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hr₂]

end TensorProduct

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G K : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] [Algebra.Smooth ℂ K.functions]

/-- A surjection from the elements with invariant classes stays surjective on the invariants. -/
theorem exists_surjective_restrict (d : HamiltonianAction P G) {μ : G.functions →ₗ[ℂ] ℂ}
    (hμ : IsNormalizedIntegral μ) {I : Ideal A} (hI : I = d.zeroFibreIdeal) {S : Subalgebra ℂ A}
    (hS : ∀ z, z ∈ S ↔ ∀ g, d.act g z - z ∈ I) {Z : Type} [CommRing Z] [Algebra ℂ Z]
    {π : S →ₐ[ℂ] Z} (hπ : Function.Surjective π) (hker : ∀ z, π z = 0 ↔ (z : A) ∈ I) :
    ∃ π₀ : d.isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z,
      IsInvariantQuotient d.isAlgebraCoaction.invariantSubalgebra d.zeroFibreIdeal π₀ ∧
        ∀ x : d.isAlgebraCoaction.invariantSubalgebra, ∃ z : S, (z : A) = x ∧ π₀ x = π z := by
  subst hI
  have hle : d.isAlgebraCoaction.invariantSubalgebra ≤ S := fun x hx ↦ (hS x).mpr fun g ↦ by
    rw [act_eq_reynolds, reynolds_point_of_mem_invariants d.coaction g hx, sub_self]
    exact zero_mem _
  refine ⟨π.comp (Subalgebra.inclusion hle), ⟨fun w ↦ ?_, fun x ↦ hker _⟩,
    fun x ↦ ⟨Subalgebra.inclusion hle x, rfl, rfl⟩⟩
  obtain ⟨z, rfl⟩ := hπ w
  have hq : Ideal.Quotient.mk d.zeroFibreIdeal z.1 ∈
      (d.isAlgebraCoaction.quotient _ d.isStable_zeroFibreIdeal).invariants :=
    d.mk_mem_reducedAlgebra.mpr ((hS z.1).mp z.2)
  obtain ⟨x, hx, hxz⟩ := (d.isAlgebraCoaction.isEquivariant_mk _ d.isStable_zeroFibreIdeal
    ).exists_invariant_preimage hμ Ideal.Quotient.mk_surjective hq
  refine ⟨⟨x, hx⟩, sub_eq_zero.mp ?_⟩
  rw [AlgHom.comp_apply, ← map_sub, hker]
  exact Ideal.Quotient.eq.mp hxz

variable {C U Z : Type} [CommRing C] [Algebra ℂ C] {R : PoissonAlgebra ℂ C} [CommRing U]
  [Algebra ℂ U] {PU : PoissonAlgebra ℂ U} [CommRing Z] [Algebra ℂ Z]

/-- Reduction in stages. -/
theorem exists_stage (d : HamiltonianAction P G) (e : HamiltonianAction P K)
    (f : HamiltonianAction R K) (T : HamiltonianAction PU K)
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    {ν : K.functions →ₗ[ℂ] ℂ} (hν : IsNormalizedIntegral ν)
    (hde : ∀ g g' x, d.act g (e.act g' x) = e.act g' (d.act g x))
    {π : d.isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] U}
    (hπ : IsInvariantQuotient d.isAlgebraCoaction.invariantSubalgebra d.zeroFibreIdeal π)
    (hπT : ∀ g (s : d.isAlgebraCoaction.invariantSubalgebra), ∃ r : d.isAlgebraCoaction.invariantSubalgebra,
      (r : A) = e.act g s ∧ π r = T.act g (π s))
    (hπn : ∀ η, ∃ r : d.isAlgebraCoaction.invariantSubalgebra,
      (r : A) = e.comoment η ∧ π r = T.comoment η)
    {ρ : (T.tensor f).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z}
    (hρ : IsInvariantQuotient (T.tensor f).isAlgebraCoaction.invariantSubalgebra
      (T.tensor f).zeroFibreIdeal ρ) :
    ∃ σ : ((d.tensor (trivial R G)).isAlgebraCoaction.invariantSubalgebra ⊓
        (e.tensor f).isAlgebraCoaction.invariantSubalgebra : Subalgebra ℂ (A ⊗[ℂ] C)) →ₐ[ℂ] Z,
      IsInvariantQuotient _ ((d.tensor (trivial R G)).zeroFibreIdeal ⊔
        (e.tensor f).zeroFibreIdeal) σ ∧
      ∀ x, ∃ y, Algebra.TensorProduct.map d.isAlgebraCoaction.invariantSubalgebra.val
          (AlgHom.id ℂ C) y = x.1 ∧
        ∀ y', Algebra.TensorProduct.map d.isAlgebraCoaction.invariantSubalgebra.val
          (AlgHom.id ℂ C) y' = x.1 →
          ∃ z : (T.tensor f).isAlgebraCoaction.invariantSubalgebra,
            (z : U ⊗[ℂ] C) = Algebra.TensorProduct.map π (AlgHom.id ℂ C) y' ∧ σ x = ρ z := by
  let S := d.isAlgebraCoaction.invariantSubalgebra
  have hcomm := d.commutes e hde
  have hS : e.coaction.IsStable (Subalgebra.toSubmodule S) := isStable_invariants_of_commute hcomm
  let eS := e.isAlgebraCoaction.restrict S hS
  have hπeq : eS.IsEquivariant T.coaction π.toLinearMap := by
    refine isEquivariant_of_forall_point fun g s ↦ ?_
    obtain ⟨r, hr₁, hr₂⟩ := hπT g s
    rw [show eS.reynolds g.toLinearMap s = r from Subtype.ext (hr₁ ▸
      ((e.isAlgebraCoaction.isEquivariant_val S hS).reynolds_apply _ s).trans
        (act_eq_reynolds e g s).symm), AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hr₂,
      act_eq_reynolds]
  choose n hn hπn using hπn
  let t : Set (S ⊗[ℂ] C) := Set.range fun η ↦ n η ⊗ₜ 1 + 1 ⊗ₜ f.comoment η
  have ht : Algebra.TensorProduct.map π (AlgHom.id ℂ C) '' t =
      Set.range (T.tensor f).comoment := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun η ↦ by simp [hπn])
  have hρ' : IsInvariantQuotient
      (T.isAlgebraCoaction.isAlgebraCoaction_tensor f.isAlgebraCoaction).invariantSubalgebra
      (Ideal.span (Algebra.TensorProduct.map π (AlgHom.id ℂ C) '' t)) ρ := by
    rw [ht]
    exact hρ
  obtain ⟨σ, hσ, hσρ⟩ := hπ.exists_stages_tensor d.isAlgebraCoaction e.isAlgebraCoaction
    f.isAlgebraCoaction hcomm hμ hν d.isStable_zeroFibreIdeal T.isAlgebraCoaction hS hπeq t hρ'
  have hJ : Ideal.span (Algebra.TensorProduct.map S.val (AlgHom.id ℂ C) '' t) =
      (e.tensor f).zeroFibreIdeal := by
    rw [zeroFibreIdeal, ← Set.range_comp]
    exact congrArg (Ideal.span ∘ Set.range) (funext fun η ↦ by simp [hn])
  have hI : d.zeroFibreIdeal.map
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] C) =
      (d.tensor (trivial R G)).zeroFibreIdeal := by
    rw [zeroFibreIdeal, Ideal.map_span, ← Set.range_comp]
    exact congrArg (Ideal.span ∘ Set.range) (funext fun ξ ↦ by simp)
  rw [hJ, hI] at hσ
  refine ⟨σ, hσ, fun x ↦ ?_⟩
  have hy : x.1 ∈ (Algebra.TensorProduct.map S.val (AlgHom.id ℂ C)).range :=
    (d.isAlgebraCoaction.invariantSubalgebra_tensor_trivial (C := C) hμ).symm ▸ x.2.1
  obtain ⟨y, hy⟩ := hy
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  have hinj : Function.Injective (Algebra.TensorProduct.map S.val (AlgHom.id ℂ C)) :=
    Module.Flat.rTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
  have hmem : Algebra.TensorProduct.map π (AlgHom.id ℂ C) y' ∈
      (T.tensor f).isAlgebraCoaction.invariantSubalgebra := by
    refine (T.tensor f).mem_invariants fun g ↦ ?_
    obtain ⟨y'', hy₁, hy₂⟩ := TensorProduct.exists_lift_map (φ := S.val) (f := e.act g)
      (hπT g) (f.act g) y'
    have hfix : Algebra.TensorProduct.map (e.act g) (f.act g) x.1 = x.1 := by
      rw [← tensor_act, act_eq_reynolds]
      exact reynolds_point_of_mem_invariants (e.tensor f).coaction g x.2.2
    rw [hy', hfix, ← hy'] at hy₁
    rw [tensor_act, ← hy₂, hinj hy₁]
  exact ⟨⟨_, hmem⟩, rfl, hσρ x y' hy' hmem⟩

end HamiltonianAction
