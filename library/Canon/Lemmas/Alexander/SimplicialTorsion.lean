/-
The simplicial torsion of a knot exterior for a representation of rank one.
-/
import Canon.Lemmas.Alexander.ExteriorTorsion
import Canon.Lemmas.Torsion.BlockDiagonal
import Canon.Lemmas.Triangulation.TwistedCellular
import Canon.Triangulation.Torsion

/-!
# The simplicial torsion of a knot exterior in rank one

Let `X` be the exterior of a knot `K` in the 3-sphere, `β` a homomorphism from the fundamental
group of `X` onto the infinite cyclic group, and `ι` a ring homomorphism from `ℤ[t, t⁻¹]` to a
field `F` with `ι (t - 1) ≠ 0`.  For the representation of rank one that sends a class `g` to
`ι (t ^ β(g))` and every triangulation of `X`, the twisted chain complex is acyclic as soon as
`ι Δ ≠ 0` for an Alexander polynomial `Δ` of `K`, and its torsion is `ι Δ / ι (t - 1)` up to
the image of a unit of `ℤ[t, t⁻¹]` (`Alexander.twistedTorsion_exterior_eq`).

The twisted boundary matrices are the images of the boundary matrices over the group ring of
the infinite cyclic group, with the index `Fin 1` of the coefficients dropped; these are the
matrices of the differentials of the cellular chain complex of the infinite cyclic covering in
the bases of lifted simplices, whose homology is that of the knot exterior with coefficients in
`ℤ[t, t⁻¹]`.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace Alexander

/-- **The simplicial torsion of a knot exterior in rank one.**  Let `β` be a homomorphism from
the fundamental group of the exterior `X` of a knot `K` onto the infinite cyclic group, `ι` a
ring homomorphism from `ℤ[t, t⁻¹]` to a field with `ι (t - 1) ≠ 0`, and `ρ` the representation
of rank one with `ρ g = ι (t ^ β(g))`.  If `ι Δ ≠ 0` for an Alexander polynomial `Δ` of `K`,
then for every triangulation of `X` and all lifts the twisted chain complex of `ρ` is acyclic,
and its torsion, for every order of the basis, is `ι u * ι Δ / ι (t - 1)` for a unit `u` of
`ℤ[t, t⁻¹]`. -/
theorem twistedTorsion_exterior_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (N : Knot.Tube K)
    (𝒯 : TriangulationB ↥N.exterior) {x₀ : ↥N.exterior}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (β : FundamentalGroup ↥N.exterior x₀ →* Multiplicative ℤ) (hβ : Function.Surjective β)
    {F : Type} [Field F] (ι : ℤ[T;T⁻¹] →+* F) (hι : ι (T 1 - 1) ≠ 0)
    (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 1) (Fin 1) F) 0 0 = ι (T (Multiplicative.toAdd (β g))))
    (Δ : ℤ[T;T⁻¹]) (hΔ : IsAlexanderPolynomial ↥K.complement Δ) (hΔι : ι Δ ≠ 0) :
    (𝒯.twistedChainComplex ρ γ).Acyclic ∧
      ∀ {M : ℕ → ℕ} (e : ∀ n, 𝒯.Simplex n × Fin 1 ≃ Fin (M n)),
        ∃ u : ℤ[T;T⁻¹]ˣ, 𝒯.twistedTorsion ρ γ e = ι u * ι Δ / ι (T 1 - 1) := by
  let := 𝒯.cwComplex
  have := 𝒯.finite_cwComplex
  obtain ⟨E, tE, aE, pcE, p, hp, hbasis⟩ := 𝒯.exists_basis_basisMatrix_eq β hβ γ
  have := hp.toContinuousConstSMul
  obtain ⟨n, P, hA, h0, h1, h2⟩ :=
    exists_homology_extendScalars_exterior K N hp (MonoidHom.id _) Function.surjective_id
  -- the Alexander polynomial `Δ` and the determinant of `P` differ by a unit
  obtain ⟨v, hv⟩ : Associated Δ P.det :=
    (hΔ.associated_or hA).elim id fun h' => h'.trans hA.associated_invert_of_knot
  have hP : ι P.det ≠ 0 := by
    rw [← hv, map_mul]
    exact mul_ne_zero hΔι (v.isUnit.map ι).ne_zero
  -- the boundary matrices over the field
  let Mι : ∀ k, Matrix (𝒯.Simplex k) (𝒯.Simplex (k + 1)) F := fun k =>
    ((𝒯.groupRingBoundary β γ k).map (groupRingHom (MonoidHom.id (Multiplicative ℤ)))).map ι
  have hentry : ∀ k, 𝒯.twistedBoundary ρ γ k =
      (Mι k).submatrix (Equiv.prodUnique (𝒯.Simplex k) (Fin 1))
        (Equiv.prodUnique (𝒯.Simplex (k + 1)) (Fin 1)) := by
    intro k
    ext ⟨a, i⟩ ⟨b, j⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change (∑ w ∈ b.1, if b.1.erase w = a.1 then
        (-1 : F) ^ (b.1.filter (· < w)).card *
          (ρ (𝒯.edgeLoop γ (b.vertex 0) (a.vertex 0)) : Matrix (Fin 1) (Fin 1) F) 0 0
        else 0) =
      ι (groupRingHom (MonoidHom.id (Multiplicative ℤ)) (∑ w ∈ b.1, if b.1.erase w = a.1 then
        (-1) ^ (b.1.filter (· < w)).card *
          MonoidAlgebra.of ℤ (Multiplicative ℤ) (β (𝒯.edgeLoop γ (b.vertex 0) (a.vertex 0)))
        else 0))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs
    · rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, groupRingHom_of,
        hρ]
      rfl
    · rw [map_zero, map_zero]
  have hMι : ∀ k, Mι k * Mι (k + 1) = 0 := by
    intro k
    have h := 𝒯.twistedBoundary_mul_twistedBoundary ρ γ k
    rw [hentry k, hentry (k + 1), Matrix.submatrix_mul_equiv] at h
    ext a b
    exact congrFun (congrFun h (a, 0)) (b, 0)
  have hM2 : ∀ k, (Mι k).submatrix (Equiv.prodUnique (𝒯.Simplex k) (Fin 1))
        (Equiv.prodUnique (𝒯.Simplex (k + 1)) (Fin 1)) *
      (Mι (k + 1)).submatrix (Equiv.prodUnique (𝒯.Simplex (k + 1)) (Fin 1))
        (Equiv.prodUnique (𝒯.Simplex (k + 1 + 1)) (Fin 1)) = 0 := by
    intro k
    rw [Matrix.submatrix_mul_equiv, hMι k]
    rfl
  -- the twisted complex is the complex of the matrices `Mι` with the indices renamed
  have htw : ∀ {M : ℕ → ℕ} (e : ∀ k, 𝒯.Simplex k × Fin 1 ≃ Fin (M k)),
      ((𝒯.twistedChainComplex ρ γ).Acyclic ↔ (Torsion.matrixComplex Mι hMι).Acyclic) ∧
        𝒯.twistedTorsion ρ γ e = Torsion.acyclicTorsion (Torsion.matrixComplex Mι hMι)
          (Torsion.matrixBasis Mι hMι fun k =>
            (Equiv.prodUnique (𝒯.Simplex k) (Fin 1)).symm.trans (e k)) := by
    intro M e
    have h := Torsion.acyclicTorsion_matrixComplex_submatrix Mι hMι
      (fun k => Equiv.prodUnique (𝒯.Simplex k) (Fin 1)) hM2 e 𝒯.numVertices
      (fun i hi => 𝒯.eq_zero_of_numVertices_lt e i hi)
    have hfun : 𝒯.twistedBoundary ρ γ = fun k =>
        (Mι k).submatrix (Equiv.prodUnique (𝒯.Simplex k) (Fin 1))
          (Equiv.prodUnique (𝒯.Simplex (k + 1)) (Fin 1)) := funext hentry
    have h' := Torsion.acyclicTorsion_matrixComplex_of_eq hfun
      (𝒯.twistedBoundary_mul_twistedBoundary ρ γ) hM2 e
    exact ⟨h'.1.trans h.1, h'.2.trans h.2⟩
  -- the complex of the matrices `Mι` comes from the cellular chains of the covering
  have hmain : ∀ {M : ℕ → ℕ} (e₀ : ∀ k, 𝒯.Simplex k ≃ Fin (M k)),
      (∀ i, 𝒯.numVertices < i → M i = 0) →
      (Torsion.matrixComplex Mι hMι).Acyclic ∧ ∃ u : ℤ[T;T⁻¹]ˣ,
        Torsion.acyclicTorsion (Torsion.matrixComplex Mι hMι) (Torsion.matrixBasis Mι hMι e₀) =
          ι u * ι Δ / ι (T 1 - 1) := by
    intro M e₀ hm
    obtain ⟨d, hd⟩ := hbasis (groupRingHom (MonoidHom.id (Multiplicative ℤ))) e₀
    obtain ⟨hac, u, hu⟩ := Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div ι _ d
      𝒯.numVertices hm (T 1 - 1) hι P hP h0 h1 h2
    obtain ⟨hiff, htor⟩ := Torsion.acyclicTorsion_extendScalars_eq_matrixComplex ι _ d
      𝒯.numVertices hm
    have hM1 : ∀ k, (Mι k).submatrix (e₀ k).symm (e₀ (k + 1)).symm *
        (Mι (k + 1)).submatrix (e₀ (k + 1)).symm (e₀ (k + 1 + 1)).symm = 0 := by
      intro k
      rw [Matrix.submatrix_mul_equiv, hMι k]
      rfl
    have hsub := Torsion.acyclicTorsion_matrixComplex_submatrix Mι hMι (fun k => (e₀ k).symm) hM1
      (fun _ => Equiv.refl _) 𝒯.numVertices hm
    have hcg := Torsion.acyclicTorsion_matrixComplex_congr
      (M₁ := fun i => (Torsion.basisMatrix _ d i).map ι)
      (M₂ := fun k => (Mι k).submatrix (e₀ k).symm (e₀ (k + 1)).symm)
      (fun i => by rw [hd i]; rfl)
      (Torsion.map_mul_map_eq_zero ι (Torsion.basisMatrix_mul _ d)) hM1
    refine ⟨hsub.1.1 (hcg.1.1 (hiff.1 hac)), u * v, ?_⟩
    have h3 : Torsion.acyclicTorsion (Torsion.matrixComplex Mι hMι)
        (Torsion.matrixBasis Mι hMι e₀) = ι u * ι P.det / ι (T 1 - 1) :=
      ((htor.symm.trans hu).symm.trans (hcg.2.trans hsub.2)).symm
    rw [h3, ← hv, Units.val_mul, map_mul, map_mul]
    ring
  refine ⟨?_, fun e => ?_⟩
  · have e : ∀ k, 𝒯.Simplex k × Fin 1 ≃ Fin (Fintype.card (𝒯.Simplex k × Fin 1)) :=
      fun k => Fintype.equivFin _
    exact (htw e).1.2 (hmain
      (fun k => (Equiv.prodUnique (𝒯.Simplex k) (Fin 1)).symm.trans (e k))
      fun i hi => 𝒯.eq_zero_of_numVertices_lt e i hi).1
  · obtain ⟨-, u, hu⟩ := hmain
      (fun k => (Equiv.prodUnique (𝒯.Simplex k) (Fin 1)).symm.trans (e k))
      fun i hi => 𝒯.eq_zero_of_numVertices_lt e i hi
    exact ⟨u, (htw e).2.trans hu⟩

end Alexander
