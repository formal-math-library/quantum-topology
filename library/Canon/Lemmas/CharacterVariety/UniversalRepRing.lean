import Canon.CharacterVariety.CharRing

/-!
# The universal property of the universal representation ring

A representation `ρ` of a group `Γ` in `SL₂(A)`, for a commutative `k`-algebra `A`, is universal
when every representation of `Γ` in `SL₂(B)` comes from it by exactly one `k`-algebra map `A → B`.
The matrices `X(γ)` over the universal representation ring are such a representation, and every
other one is obtained from it by an isomorphism.

## Main result

* `CharacterVariety.RepRing.isUniversal_iff_existsUnique_algEquiv`
-/

open Matrix

namespace CharacterVariety.RepRing

universe u v

/-- **A representation `ρ` of `Γ` in `SL₂(A)` is universal if and only if `A` is the universal
representation ring** by an isomorphism that carries every `X(γ)` to `ρ γ`; there is at most one
such isomorphism. -/
theorem isUniversal_iff_existsUnique_algEquiv {k : Type u} [CommRing k] {Γ : Type v} [Group Γ]
    {A : Type (max u v)} [CommRing A] [Algebra k A] (ρ : Γ →* SpecialLinearGroup (Fin 2) A) :
    (∀ (B : Type (max u v)) [CommRing B] [Algebra k B] (σ : Γ →* SpecialLinearGroup (Fin 2) B),
      ∃! f : A →ₐ[k] B, ∀ γ, (ρ γ).1.map f = (σ γ).1) ↔
      ∃! e : RepRing k Γ ≃ₐ[k] A, ∀ γ, (univMatrix k Γ γ).map e = (ρ γ).1 := by
  constructor
  · intro h
    obtain ⟨g, hg, -⟩ := h (RepRing k Γ) (univRep k Γ)
    replace hg (γ : Γ) : (ρ γ).1.map g = univMatrix k Γ γ := hg γ
    have hgl : g.comp (liftHom ρ) = AlgHom.id k _ := algHom_ext_univMatrix k Γ fun γ => by
      rw [AlgHom.coe_comp, ← Matrix.map_map, map_liftHom_univMatrix, hg]
      exact (Matrix.map_id _).symm
    have hlg : (liftHom ρ).comp g = AlgHom.id k A := (h A ρ).unique
      (fun γ => by rw [AlgHom.coe_comp, ← Matrix.map_map, hg, map_liftHom_univMatrix])
      fun γ => Matrix.map_id _
    refine ⟨.ofAlgHom (liftHom ρ) g hlg hgl, map_liftHom_univMatrix ρ, fun e he => ?_⟩
    have h' : e.toAlgHom = liftHom ρ := algHom_ext_univMatrix k Γ fun γ =>
      (he γ).trans (map_liftHom_univMatrix ρ γ).symm
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h' x
  · rintro ⟨e, he, -⟩ B _ _ σ
    refine ⟨(liftHom σ).comp e.symm.toAlgHom, fun γ => ?_, fun f hf => ?_⟩
    · rw [← he, Matrix.map_map, ← map_liftHom_univMatrix (k := k) σ γ]
      exact congrArg _ (funext fun x => congrArg (liftHom σ) (e.symm_apply_apply x))
    · have h : f.comp e.toAlgHom = liftHom σ := algHom_ext_univMatrix k Γ fun γ => by
        rw [map_liftHom_univMatrix, ← hf γ, ← he, Matrix.map_map]
        rfl
      rw [← h]
      exact AlgHom.ext fun x => congrArg f (e.apply_symm_apply x).symm

end CharacterVariety.RepRing
