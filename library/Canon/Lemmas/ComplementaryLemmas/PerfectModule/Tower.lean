import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Quotient
import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Retract

/-!
# Perfect modules in a tower of rings

Let `C → A → B` be homomorphisms of commutative rings and `M` a module over `B` that has a finite
resolution by finitely generated projective modules over `A`.  If `B` has one over `C`, then so has
`M`. Nothing is asked of `A` over `C` or of `B` over `A`: as `M` is a module over `B`, it is a
retract of its derived base change from `A` to `B`, which is perfect over `B`.
-/

universe u

open TensorProduct

namespace ComplementaryLemmas

variable {C A B : Type u} [CommRing C] [CommRing A] [CommRing B] [Algebra C A] [Algebra A B]
  [Algebra C B] [IsScalarTower C A B]

/-- The base change to `B` of a finitely generated projective module over `A` has a finite
resolution over `C`, if `B` has one. -/
theorem resolved_baseChange (hB : Resolved C B) (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] : Resolved C (B ⊗[A] P) :=
  Resolved.restrictScalars hB (.of_projective (R := B) _)

/-- A linear map from a module with a finite resolution over `A` to a module over `B` factors
through a complex of modules with finite resolutions over `C`, if `B` has one over `C`. -/
theorem factorsBy_of_resolvedBy (hB : Resolved C B) {n : ℕ} {N L : Type u} [AddCommGroup N]
    [Module A N] [Module C N] [IsScalarTower C A N] [AddCommGroup L] [Module B L] [Module A L]
    [Module C L] [IsScalarTower A B L] [IsScalarTower C A L] [IsScalarTower C B L]
    (hN : ResolvedBy A n N) (f : N →ₗ[A] L) : FactorsBy C n (f.restrictScalars C) := by
  induction n generalizing N L with
  | zero =>
    have := hN.1
    have := hN.2
    refine ⟨B ⊗[A] N, inferInstance, inferInstance, (TensorProduct.mk A B N 1).restrictScalars C,
      (f.liftBaseChange B).restrictScalars C, resolved_baseChange hB N, ?_⟩
    exact LinearMap.ext fun x => by simp
  | succ n ih =>
    obtain ⟨P, _, _, p, h1, h2, h3, h4⟩ := hN
    let _ : Module C P := Module.compHom P (algebraMap C A)
    have : IsScalarTower C A P := ⟨fun c a x => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
    let ε : B ⊗[A] P →ₗ[B] L := (f ∘ₗ p).liftBaseChange B
    have hε : ∀ x, ε (1 ⊗ₜ x) = f (p x) := fun x => by simp [ε]
    let g : LinearMap.ker p →ₗ[A] LinearMap.ker ε :=
      { toFun x := ⟨1 ⊗ₜ (x : P), by
          have hx : p x = 0 := x.2
          rw [LinearMap.mem_ker, hε, hx, map_zero]⟩
        map_add' x y := Subtype.ext (tmul_add _ _ _)
        map_smul' a x := Subtype.ext (tmul_smul _ _ _) }
    let e₁ : LinearMap.ker (p.restrictScalars C) →ₗ[C] LinearMap.ker p :=
      { toFun x := ⟨x, x.2⟩
        map_add' x y := rfl
        map_smul' c x := rfl }
    let e₂ : LinearMap.ker ε →ₗ[C] LinearMap.ker (ε.restrictScalars C) :=
      { toFun x := ⟨x, x.2⟩
        map_add' x y := rfl
        map_smul' c x := rfl }
    refine ⟨P, _, _, p.restrictScalars C, B ⊗[A] P, inferInstance, inferInstance,
      (TensorProduct.mk A B P 1).restrictScalars C, ε.restrictScalars C,
      e₂ ∘ₗ (g.restrictScalars C ∘ₗ e₁), h3, resolved_baseChange hB P, LinearMap.ext hε, rfl, ?_⟩
    have h5 := ih (N := LinearMap.ker p) (L := LinearMap.ker ε) h4 g
    exact FactorsBy.comp_left (N := LinearMap.ker ε) (N' := LinearMap.ker (ε.restrictScalars C))
      (FactorsBy.comp_right (M' := LinearMap.ker (p.restrictScalars C)) h5 e₁) e₂

/-- Let `C → A → B` be homomorphisms of commutative rings.  A module over `B` that has a finite
resolution over `A` has one over `C`, if `B` has one over `C`. -/
theorem Resolved.of_tower (hB : Resolved C B) {M : Type u} [AddCommGroup M] [Module B M]
    [Module A M] [Module C M] [IsScalarTower A B M] [IsScalarTower C A M] [IsScalarTower C B M]
    (hM : Resolved A M) : Resolved C M := by
  obtain ⟨n, h⟩ := hM
  exact .of_factorsBy_id (factorsBy_of_resolvedBy hB h LinearMap.id)

section Ideals

variable {Z : Type u} [CommRing Z] {K J J' I : Ideal Z} {M : Type u} [AddCommGroup M] [Module Z M]

/-- Let `K ≤ J' ≤ J` be ideals and `M` a module killed by `J`.  If `M` has a finite resolution over
`Z ⧸ J'` and `Z ⧸ J` has one over `Z ⧸ K`, then `M` has one over `Z ⧸ K`. -/
theorem resolved_tensor_of_tower (hK : K ≤ J') (hJ : J' ≤ J) (hM : ∀ z ∈ J, ∀ m : M, z • m = 0)
    (hB : Resolved (Z ⧸ K) ((Z ⧸ K) ⊗[Z] (Z ⧸ J)))
    (h : Resolved (Z ⧸ J') ((Z ⧸ J') ⊗[Z] M)) : Resolved (Z ⧸ K) ((Z ⧸ K) ⊗[Z] M) := by
  let _ : Algebra (Z ⧸ K) (Z ⧸ J') := (Ideal.Quotient.factor hK).toAlgebra
  let _ : Algebra (Z ⧸ J') (Z ⧸ J) := (Ideal.Quotient.factor hJ).toAlgebra
  let _ : Algebra (Z ⧸ K) (Z ⧸ J) := (Ideal.Quotient.factor (hK.trans hJ)).toAlgebra
  have : IsScalarTower Z (Z ⧸ K) (Z ⧸ J) := .of_algebraMap_eq' rfl
  have : IsScalarTower Z (Z ⧸ J') (Z ⧸ J) := .of_algebraMap_eq' rfl
  have : IsScalarTower (Z ⧸ K) (Z ⧸ J') (Z ⧸ J) := .of_algebraMap_eq' (by
    refine RingHom.ext fun x => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)
  obtain ⟨e⟩ := nonempty_equiv_tensor (J := K) (M := Z ⧸ J)
  obtain ⟨e₁⟩ := nonempty_tensor_equiv hM hJ
  obtain ⟨e₂⟩ := nonempty_tensor_equiv hM (hK.trans hJ)
  exact (Resolved.of_tower (hB.of_equiv e.symm) (h.of_equiv e₁)).of_equiv e₂.symm

/-- **Perfect quotients do not depend on the presentation.**  Let `J` and `J'` be two families of
ideals, each cofinal in the other, in which the ideals `J i ⧸ J j` and `J' i ⧸ J' j` have finite
resolutions over `Z ⧸ J j` and `Z ⧸ J' j`.  If `Z ⧸ I` has a finite resolution over some `Z ⧸ J i`
with `J i ≤ I`, then it has one over some `Z ⧸ J' i` with `J' i ≤ I`. -/
theorem exists_resolved_of_cofinal {ι ι' : Type*} (J : ι → Ideal Z) (J' : ι' → Ideal Z)
    (h₁ : ∀ i, ∃ i', J' i' ≤ J i) (h₂ : ∀ i', ∃ i, J i ≤ J' i')
    (hJ : ∀ i j, J j ≤ J i → Resolved (Z ⧸ J j) ((J i).map (Ideal.Quotient.mk (J j))))
    (hJ' : ∀ i j, J' j ≤ J' i → Resolved (Z ⧸ J' j) ((J' i).map (Ideal.Quotient.mk (J' j))))
    (h : ∃ i, J i ≤ I ∧ Resolved (Z ⧸ J i) ((Z ⧸ J i) ⊗[Z] (Z ⧸ I))) :
    ∃ i, J' i ≤ I ∧ Resolved (Z ⧸ J' i) ((Z ⧸ J' i) ⊗[Z] (Z ⧸ I)) := by
  have hk : ∀ {K : Ideal Z}, K ≤ I → ∀ z ∈ K, ∀ m : Z ⧸ I, z • m = 0 := fun hK z hz m => by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (hK hz),
      zero_mul]
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨i', hi'⟩ := h₁ i
  obtain ⟨j, hj⟩ := h₂ i'
  obtain ⟨j', hj'⟩ := h₁ j
  have h3 := resolved_tensor_of_le (hj.trans hi') (hk hi)
    ((resolved_tensor_quotient_iff (hj.trans hi')).2 (hJ i j (hj.trans hi'))) h
  exact ⟨j', hj'.trans (hj.trans (hi'.trans hi)), resolved_tensor_of_tower hj' hj
    (hk (hi'.trans hi)) ((resolved_tensor_quotient_iff (hj'.trans hj)).2
      (hJ' i' j' (hj'.trans hj))) h3⟩

end Ideals

end ComplementaryLemmas
