import Canon.Other.Proofs.Lemmas.KnotPolynomial.LaurentShapiro
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SemilinearFitting
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedUnique

/-!
# Alexander polynomials under a change of meridians

If an isomorphism of groups carries one homomorphism onto a lattice to another followed by an
isomorphism of lattices, the change of exponents carries the multivariable Alexander polynomials,
and the symmetrised ones, along.

## Main results

* `Canon.IsMultivariableAlexanderPolynomial.map_exponents`
* `Canon.IsSymmetrisedAlexanderPolynomial.map_exponents`
-/

noncomputable section

open AddMonoidAlgebra groupHomology

namespace Canon

variable {π π' ι ι' : Type} [Group π] [Group π'] {φ : π →* Multiplicative (ι → ℤ)}
  {ψ : π' →* Multiplicative (ι' → ℤ)}

/-- A change of meridians carries the first homology along, semilinearly. -/
theorem exists_semilinear_H1 (e : π ≃* π') (α : (ι → ℤ) ≃+ (ι' → ℤ))
    (hφ : Function.Surjective φ) (h : ∀ g, (ψ (e g)).toAdd = α (φ g).toAdd) :
    ∃ G : H1 (Rep.of (exponentRepresentation φ)) ≃+ H1 (Rep.of (exponentRepresentation ψ)),
      ∀ (r : AddMonoidAlgebra ℤ (ι → ℤ)) (x : H1 (Rep.of (exponentRepresentation φ))),
        G (r • x) = mapDomainRingEquiv ℤ α r • G x := by
  have hψ : Function.Surjective ψ := fun v => by
    obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (α.symm v.toAdd))
    exact ⟨e g, Multiplicative.toAdd.injective (by
      rw [h, hg, toAdd_ofAdd, α.apply_symm_apply])⟩
  have hker : ∀ g, ψ (e g) = 1 ↔ φ g = 1 := fun g => by
    rw [← toAdd_eq_zero (x := ψ (e g)), h, map_eq_zero_iff α α.injective, toAdd_eq_zero]
  let K : φ.ker ≃* ψ.ker :=
    { toFun := fun c => ⟨e c, (hker c).2 c.2⟩
      invFun := fun c => ⟨e.symm c, (hker _).1 (by rw [e.apply_symm_apply]; exact c.2)⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply c)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply c)
      map_mul' := fun c d => Subtype.ext (map_mul e c.1 d.1) }
  obtain ⟨F, hF⟩ := exists_kernelAbelianizationEquiv_H1 φ hφ
  obtain ⟨F', hF'⟩ := exists_kernelAbelianizationEquiv_H1 ψ hψ
  let G := F.symm.trans ((MulEquiv.toAdditive K.abelianizationCongr).trans F')
  have hG : ∀ c : φ.ker, G (F (Additive.ofMul (Abelianization.of c))) =
      F' (Additive.ofMul (Abelianization.of (K c))) := fun c => by
    simp [G]
  refine ⟨G, fun r => ?_⟩
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => intro x; simp
  | add r s hr hs => intro x; rw [add_smul, map_add, hr, hs, map_add, add_smul]
  | single v a =>
    intro x
    obtain ⟨u, hu⟩ := hφ (Multiplicative.ofAdd (-v))
    obtain ⟨q, hq⟩ := F.surjective x
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
    obtain rfl : q = Additive.ofMul (Abelianization.of c) := congrArg Additive.ofMul hc.symm
    subst hq
    let c' : φ.ker := ⟨u * c * u⁻¹, φ.normal_ker.conj_mem c c.2 u⟩
    have h1 := hF u c c' rfl
    rw [hu, toAdd_ofAdd, neg_neg] at h1
    have h2 := hF' (e u) (K c) (K c') (by simp [K, c'])
    rw [h, hu, toAdd_ofAdd, map_neg, neg_neg] at h2
    rw [show single v a = a • (single v 1 : AddMonoidAlgebra ℤ (ι → ℤ)) by
        rw [smul_single, smul_eq_mul, mul_one], smul_assoc, map_zsmul, ← h1, hG, h2,
      map_zsmul, mapDomainRingEquiv_single, smul_assoc, hG]

/-- A change of meridians carries the multivariable Alexander polynomials along. -/
theorem IsMultivariableAlexanderPolynomial.map_exponents (e : π ≃* π')
    (α : (ι → ℤ) ≃+ (ι' → ℤ)) (hφ : Function.Surjective φ)
    (h : ∀ g, (ψ (e g)).toAdd = α (φ g).toAdd) {Δ : AddMonoidAlgebra ℤ (ι → ℤ)}
    (hΔ : IsMultivariableAlexanderPolynomial φ Δ) :
    IsMultivariableAlexanderPolynomial ψ (mapDomain α Δ) := by
  obtain ⟨G, hG⟩ := exists_semilinear_H1 e α hφ h
  set E := mapDomainRingEquiv ℤ α
  have hfit := fittingIdeal_eq_map_of_semilinear E G hG
  show IsModuleOrder _ _ (E Δ)
  refine ⟨?_, fun d hd => ?_⟩
  · rw [hfit, ← Set.image_singleton, ← Ideal.map_span]
    exact Ideal.map_mono hΔ.1
  · rw [hfit, ← E.apply_symm_apply d, ← Set.image_singleton, ← Ideal.map_span,
      Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective E E.bijective] at hd
    rw [← E.apply_symm_apply d, ← Set.image_singleton, ← Ideal.map_span, ← Set.image_singleton,
      ← Ideal.map_span]
    exact Ideal.map_mono (hΔ.2 _ hd)

/-- A change of meridians carries the symmetrised Alexander polynomials along. -/
theorem IsSymmetrisedAlexanderPolynomial.map_exponents (e : π ≃* π')
    (α : (ι → ℤ) ≃+ (ι' → ℤ)) (hφ : Function.Surjective φ)
    (h : ∀ g, (ψ (e g)).toAdd = α (φ g).toAdd) (A : (ι → ℚ) →+ (ι' → ℚ))
    (hA : ∀ v : ι → ℤ, A (fun i => (v i : ℚ)) = fun i => (α v i : ℚ))
    {p : AddMonoidAlgebra ℤ (ι → ℚ)} (hp : IsSymmetrisedAlexanderPolynomial φ p) :
    IsSymmetrisedAlexanderPolynomial ψ (mapDomain A p) := by
  obtain ⟨⟨Δ, k, hΔ, rfl⟩, hsym⟩ := hp
  have hcomp : ∀ {B C D : Type} (g : C → D) (f : B → C) (q : AddMonoidAlgebra ℤ B),
      mapDomain g (mapDomain f q) = mapDomain (g ∘ f) q := fun g f q => by
    ext : 1
    simp [mapDomain, Finsupp.mapDomain_comp]
  have hneg : ∀ q : AddMonoidAlgebra ℤ (ι → ℚ),
      mapDomain Neg.neg (mapDomain A q) = mapDomain A (mapDomain Neg.neg q) := fun q => by
    rw [hcomp, hcomp]
    exact congrArg (fun f => mapDomain f q) (funext fun v => (map_neg A v).symm)
  refine ⟨⟨mapDomain α Δ, α k, hΔ.map_exponents e α hφ h, ?_⟩, ?_⟩
  · have hk : A (fun i => (k i : ℚ) / 2) = fun i => (α k i : ℚ) / 2 := by
      have h2 := map_add A (fun i => (k i : ℚ) / 2) (fun i => (k i : ℚ) / 2)
      rw [show ((fun i => (k i : ℚ) / 2) + fun i => (k i : ℚ) / 2) = fun i => (k i : ℚ) from
        funext fun i => add_halves _, hA] at h2
      funext i
      have := congrFun h2 i
      simp only [Pi.add_apply] at this
      linarith
    rw [mapDomain_mul, mapDomain_single, hk]
    refine congrArg _ ?_
    rw [rationalExponents, rationalExponents, hcomp, hcomp]
    exact congrArg (fun f => mapDomain f Δ) (funext hA)
  · rcases hsym with e' | e'
    · exact Or.inl (by rw [hneg, e'])
    · refine Or.inr ?_
      rw [hneg, e']
      exact map_neg (mapDomainRingHom ℤ A) _

end Canon

end
