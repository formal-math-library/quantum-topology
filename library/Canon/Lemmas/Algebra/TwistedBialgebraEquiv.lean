import Canon.Lemmas.Algebra.TwistedBialgebraTransfer

/-!
# Transport of a twisted bialgebra structure along a semilinear ring isomorphism

Let `B'` be a graded algebra over `R'` and `B` a graded algebra over `R`, let `τ : R' → R` be a
bijective ring homomorphism and `ψ : B' → B` a bijective ring homomorphism with
`ψ (r • x) = τ r • ψ x` that takes the part of degree `ν` of `B'` into that of `B`.  If a
comultiplication `Δ'` makes `B'` a twisted bialgebra for a unit `q'`, and a linear map `Δ` on `B`
satisfies `Δ ∘ ψ = (ψ ⊗ ψ) ∘ Δ'`, then `Δ` makes `B` a twisted bialgebra for `τ q'`
(`IsTwistedBialgebra.of_bijective`).

The relation `Δ ∘ ψ = (ψ ⊗ ψ) ∘ Δ'` is stated on finite sums of pure tensors, written as sums
over lists, so that the statement does not mention the semilinear map `ψ ⊗ ψ`.

The proof is `IsTwistedBialgebra.of_ringHom` for the inverses of `ψ` and `τ`: the inverse of `ψ`
preserves degrees (`IsTwistedBialgebra.mem_of_map_mem`), and its tensor square and cube are
injective, `ψ ⊗ ψ` and `ψ ⊗ ψ ⊗ ψ` being left inverses.
-/

open scoped TensorProduct DirectSum

namespace IsTwistedBialgebra

open TwistedBialgebra

variable {R R' : Type*} [CommRing R] [CommRing R'] {τ : R' →+* R}
variable {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
variable {B B' : Type*} [Ring B] [Algebra R B] [Ring B'] [Algebra R' B']
variable {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ] {ℬ' : Γ → Submodule R' B'} [GradedAlgebra ℬ']
variable {ψ : B' →+* B}

/-- An injective degree-preserving ring homomorphism of graded algebras reflects degrees: an
element whose image is homogeneous of degree `ν` is homogeneous of degree `ν`. -/
theorem mem_of_map_mem (hψ : Function.Injective ψ)
    (hℬ : ∀ (ν : Γ) (x : B'), x ∈ ℬ' ν → ψ x ∈ ℬ ν) {ν : Γ} {x : B'} (hx : ψ x ∈ ℬ ν) :
    x ∈ ℬ' ν := by
  have h1 := map_proj_of_ringHom hℬ ν x
  rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same ℬ hx] at h1
  rw [← hψ h1]
  exact SetLike.coe_mem _

/-- **Transport of a twisted bialgebra structure.**  Let `τ : R' → R` be a bijective ring
homomorphism with `τ q' = q` and `ψ : B' → B` a bijective ring homomorphism with
`ψ (r • x) = τ r • ψ x` that preserves degrees.  Suppose that `Δ ∘ ψ = (ψ ⊗ ψ) ∘ Δ'` (`hΔ`: if
the value of `Δ'` at `x` is a sum of pure tensors, then the value of `Δ` at `ψ x` is the sum of
their images).  If `Δ'` makes `B'` a twisted bialgebra for `q'`, then `Δ` makes `B` a twisted
bialgebra for `q`. -/
theorem of_bijective (hτ : Function.Bijective τ) {q : Rˣ} {q' : R'ˣ} (hq : τ q' = q)
    (b : Γ →+ Γ →+ ℤ) (hψ : Function.Bijective ψ)
    (hψτ : ∀ (r : R') (x : B'), ψ (r • x) = τ r • ψ x)
    (hℬ : ∀ (ν : Γ) (x : B'), x ∈ ℬ' ν → ψ x ∈ ℬ ν)
    {Δ : B →ₗ[R] B ⊗[R] B} {Δ' : B' →ₗ[R'] B' ⊗[R'] B'}
    (hΔ : ∀ (x : B') (l : List (B' × B')), Δ' x = (l.map fun p => p.1 ⊗ₜ[R'] p.2).sum →
      Δ (ψ x) = (l.map fun p => ψ p.1 ⊗ₜ[R] ψ p.2).sum)
    (h : IsTwistedBialgebra q' b ℬ' Δ') : IsTwistedBialgebra q b ℬ Δ := by
  let e : B' ≃+* B := RingEquiv.ofBijective ψ hψ
  let s : R' ≃+* R := RingEquiv.ofBijective τ hτ
  have he : ∀ x : B, ψ (e.symm x) = x := e.apply_symm_apply
  have he' : ∀ x : B', e.symm (ψ x) = x := e.symm_apply_apply
  have hs : ∀ r : R, τ (s.symm r) = r := s.apply_symm_apply
  have hs' : ∀ r : R', s.symm (τ r) = r := s.symm_apply_apply
  refine of_ringHom (σ := (s.symm : R →+* R')) (φ := (e.symm : B →+* B')) s.symm.injective
    ?_ b ?_ ?_ ?_ ?_ ?_ ?_ h
  · -- the units
    rw [← hq]
    exact hs' _
  · -- semilinearity of the inverse
    intro r x
    refine hψ.1 ?_
    change ψ (e.symm (r • x)) = ψ (s.symm r • e.symm x)
    rw [he, hψτ, hs, he]
  · -- the inverse preserves degrees
    intro ν x hx
    refine mem_of_map_mem hψ.1 hℬ ?_
    change ψ (e.symm x) ∈ ℬ ν
    rwa [he]
  · -- the tensor square of the inverse is injective
    intro l l' hl
    have h1 := congrArg (TensorProduct.map (semilinearOfRingHom ψ hψτ)
      (semilinearOfRingHom ψ hψτ)) hl
    have h2 : ∀ l : List (B × B), (l.map fun p => (e.symm : B →+* B') p.1 ⊗ₜ[R']
        (e.symm : B →+* B') p.2) =
        (l.map (Prod.map e.symm e.symm)).map fun p => p.1 ⊗ₜ[R'] p.2 := by
      intro l
      rw [List.map_map]
      rfl
    rw [h2, h2, map_semilinearOfRingHom_sum, map_semilinearOfRingHom_sum, List.map_map,
      List.map_map] at h1
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, he] using h1
  · -- the tensor cube of the inverse is injective
    intro l l' hl
    have h1 := congrArg (TensorProduct.map (semilinearOfRingHom ψ hψτ)
      (TensorProduct.map (semilinearOfRingHom ψ hψτ) (semilinearOfRingHom ψ hψτ))) hl
    have h2 : ∀ l : List (B × B × B), (l.map fun p => (e.symm : B →+* B') p.1 ⊗ₜ[R']
        ((e.symm : B →+* B') p.2.1 ⊗ₜ[R'] (e.symm : B →+* B') p.2.2)) =
        (l.map (Prod.map e.symm (Prod.map e.symm e.symm))).map
          fun p => p.1 ⊗ₜ[R'] (p.2.1 ⊗ₜ[R'] p.2.2) := by
      intro l
      rw [List.map_map]
      rfl
    rw [h2, h2, map_map_semilinearOfRingHom_sum, map_map_semilinearOfRingHom_sum, List.map_map,
      List.map_map] at h1
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, he] using h1
  · -- the comultiplications
    intro x
    obtain ⟨l, hl⟩ := exists_list_eq_sum_tmul (Δ' (e.symm x))
    refine ⟨l.map (Prod.map ψ ψ), ?_, ?_⟩
    · have h1 := hΔ (e.symm x) l hl
      rw [he] at h1
      rw [h1, List.map_map]
      rfl
    · change Δ' (e.symm x) = _
      rw [hl, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      change p.1 ⊗ₜ[R'] p.2 = e.symm (ψ p.1) ⊗ₜ[R'] e.symm (ψ p.2)
      rw [he', he']
  · -- the counit
    intro ε' _ x
    exact ⟨τ (ε' (e.symm x)), hs' _⟩

end IsTwistedBialgebra
