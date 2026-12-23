/-
Quasi-equivalence of representations of a star algebra.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.VonNeumann.OrbitImage

/-!
# Quasi-equivalent representations

* `StarAlgHom.IsQuasiEquivalent.trans`, `StarAlgHom.IsQuasiEquivalent.comp_starAlgEquiv`:
  quasi-equivalence is transitive and is carried along isomorphisms of the algebra.
* `StarAlgHom.IsIrreducibleRep.comp_starAlgEquiv`: so is irreducibility.
* `StarAlgHom.IsGNSTriple.comp_starAlgEquiv`: so are GNS triples.
* `StarAlgHom.isQuasiEquivalent_of_vectorFunctional`: a representation generating a factor is
  quasi-equivalent to the cyclic representations of its vector functionals.
-/

open scoped InnerProductSpace

universe u v w

namespace StarAlgHom

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B] {B' : Type*} [Ring B'] [Algebra ℂ B']
  [StarRing B']
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} {σ : B →⋆ₐ[ℂ] (L →L[ℂ] L)}

/-- Quasi-equivalence is transitive. -/
theorem IsQuasiEquivalent.trans (h : π.IsQuasiEquivalent ρ) (h' : ρ.IsQuasiEquivalent σ) :
    π.IsQuasiEquivalent σ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun b x hx => he' b _ (he b x hx)⟩

/-- An isomorphism of the algebra does not change the image of a representation. -/
theorem range_comp_starAlgEquiv (π : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (f : B' ≃⋆ₐ[ℂ] B) :
    Set.range (π.comp (f : B' →⋆ₐ[ℂ] B)) = Set.range π := by
  ext x
  exact ⟨fun ⟨b, hb⟩ => ⟨f b, hb⟩, fun ⟨b, hb⟩ => ⟨f.symm b, by simpa using hb⟩⟩

/-- An isomorphism of the algebra does not change the generated algebra. -/
theorem generatedVonNeumannAlgebra_comp_starAlgEquiv (π : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (f : B' ≃⋆ₐ[ℂ] B) :
    (π.comp (f : B' →⋆ₐ[ℂ] B)).generatedVonNeumannAlgebra.toStarSubalgebra =
      π.generatedVonNeumannAlgebra.toStarSubalgebra := by
  simp only [generatedVonNeumannAlgebra, range_comp_starAlgEquiv]

/-- Equal subalgebras are isomorphic by the identity. -/
private theorem exists_starAlgEquiv_of_eq {S T : StarSubalgebra ℂ (H →L[ℂ] H)} (h : S = T) :
    ∃ i : S ≃⋆ₐ[ℂ] T, ∀ x : S, (i x : H →L[ℂ] H) = x := by
  subst h
  exact ⟨StarAlgEquiv.refl ℂ S, fun _ => rfl⟩

/-- Quasi-equivalence is carried along isomorphisms of the algebra. -/
theorem IsQuasiEquivalent.comp_starAlgEquiv (h : π.IsQuasiEquivalent ρ) (f : B' ≃⋆ₐ[ℂ] B) :
    (π.comp (f : B' →⋆ₐ[ℂ] B)).IsQuasiEquivalent (ρ.comp (f : B' →⋆ₐ[ℂ] B)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, hi⟩ := exists_starAlgEquiv_of_eq (generatedVonNeumannAlgebra_comp_starAlgEquiv π f)
  obtain ⟨j, hj⟩ :=
    exists_starAlgEquiv_of_eq (generatedVonNeumannAlgebra_comp_starAlgEquiv ρ f).symm
  exact ⟨i.trans (e.trans j), fun b x hx => (hj _).trans (he (f b) _ ((hi x).trans hx))⟩

/-- Irreducibility is carried along isomorphisms of the algebra. -/
theorem IsIrreducibleRep.comp_starAlgEquiv (h : π.IsIrreducibleRep) (f : B' ≃⋆ₐ[ℂ] B) :
    (π.comp (f : B' →⋆ₐ[ℂ] B)).IsIrreducibleRep :=
  ⟨h.1, fun S hS hinv => h.2 S hS fun b x hx => by
    simpa using hinv (f.symm b) x hx⟩

/-- GNS triples are carried along isomorphisms of the algebra. -/
theorem IsGNSTriple.comp_starAlgEquiv {φ : B →ₗ[ℂ] ℂ} {Ω : H} (h : π.IsGNSTriple φ Ω)
    (f : B' ≃⋆ₐ[ℂ] B) :
    (π.comp (f : B' →⋆ₐ[ℂ] B)).IsGNSTriple (φ.comp f.toAlgEquiv.toLinearMap) Ω :=
  ⟨fun b => h.inner_apply (f b), by
    have h' := h.denseRange
    rw [DenseRange, ← f.surjective.range_comp] at h'
    exact h'⟩

variable {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] {π'' : C →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {ρ'' : C →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A representation generating a factor is quasi-equivalent to every cyclic representation
whose functional is one of its vector functionals. -/
theorem isQuasiEquivalent_of_vectorFunctional
    (hfac : π''.generatedVonNeumannAlgebra.IsFactorB) {φ : C →ₗ[ℂ] ℂ} {Θ : K}
    (hρ : ρ''.IsGNSTriple φ Θ) (hΘ : Θ ≠ 0) (η : H) (hφ : ∀ c, φ c = ⟪η, π'' c η⟫_ℂ) :
    π''.IsQuasiEquivalent ρ'' := by
  set ξ : lp (fun _ : Unit => H) 2 := lp.single 2 () η
  obtain ⟨Φ, hΦ⟩ := hfac.exists_starAlgEquiv_of_cyclic π''
    (apply_mem_generatedVonNeumannAlgebra π'') (coe_generatedVonNeumannAlgebra π'').le
    ρ'' hΘ hρ.denseRange ξ
    (fun c => by
      rw [hρ.inner_apply, hφ]
      rw [VonNeumannAlgebra.vecSum_eq_tsum, tsum_fintype]
      simp [ξ]) ρ''.generatedVonNeumannAlgebra (coe_generatedVonNeumannAlgebra ρ'')
  exact ⟨Φ, fun c x hx => by
    rw [show x = ⟨π'' c, apply_mem_generatedVonNeumannAlgebra π'' c⟩ from Subtype.ext hx]
    exact hΦ c⟩

end StarAlgHom
