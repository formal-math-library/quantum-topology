import Canon.AlgebraicTopology.HQFT.Basic

/-!
# Isomorphisms of homotopy quantum field theories

* `HQFT.isIso_iff_bijective`: a morphism of HQFTs is an isomorphism exactly when all its
  components are bijective.
* `HQFT.nonempty_iso_iff`: two HQFTs are isomorphic exactly when there is such a morphism.
-/

open CategoryTheory TensorProduct

universe u v w

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [CommRing K]
  {H H' : HQFT.{u} X x n K}

/-- A morphism of HQFTs is an isomorphism exactly when all its components are bijective. -/
theorem isIso_iff_bijective (f : H ⟶ H') :
    IsIso f ↔ ∀ M, Function.Bijective (Hom.app f M) := by
  refine ⟨fun _ M => Function.bijective_iff_has_inverse.2 ⟨Hom.app (inv f) M, fun a => ?_,
    fun a => ?_⟩, fun hf => ?_⟩
  · exact LinearMap.congr_fun (congrArg (fun g : H ⟶ H => Hom.app g M) (IsIso.hom_inv_id f)) a
  · exact LinearMap.congr_fun (congrArg (fun g : H' ⟶ H' => Hom.app g M) (IsIso.inv_hom_id f)) a
  · let e M := LinearEquiv.ofBijective (Hom.app f M) (hf M)
    have key : ∀ {A B A' B' : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A']
        [AddCommGroup B'] [Module K A] [Module K B] [Module K A'] [Module K B'] (p : A ≃ₗ[K] A')
        (q : B ≃ₗ[K] B') {g : A →ₗ[K] B} {g' : A' →ₗ[K] B'},
        q.toLinearMap ∘ₗ g = g' ∘ₗ p.toLinearMap →
        q.symm.toLinearMap ∘ₗ g' = g ∘ₗ p.symm.toLinearMap := by
      intro A B A' B' _ _ _ _ _ _ _ _ p q g g' h
      ext a
      simpa using congrArg q.symm (LinearMap.congr_fun h (p.symm a)).symm
    exact ⟨({
      app := fun M => (e M).symm.toLinearMap
      app_act := fun {M N} a => key (e M) (e N) (f.app_act a)
      app_tensor := fun {M N L} D =>
        (key (e L) (TensorProduct.congr (e M) (e N)) (f.app_tensor D).symm).symm
      app_unit := fun M h => (key (e M) (.refl K K) (f.app_unit M h).symm).symm
      app_τ := fun W => key (e W.xBase₀) (e W.xBase₁) (f.app_τ W) } : Hom H' H),
      Hom.ext (funext fun M => (e M).symm_comp), Hom.ext (funext fun M => (e M).comp_symm)⟩

/-- Two HQFTs are isomorphic exactly when there is a morphism with bijective components. -/
theorem nonempty_iso_iff :
    Nonempty (H ≅ H') ↔ ∃ f : H ⟶ H', ∀ M, Function.Bijective (Hom.app f M) :=
  ⟨fun ⟨i⟩ => ⟨i.hom, (isIso_iff_bijective _).1 inferInstance⟩,
    fun ⟨f, hf⟩ => have := (isIso_iff_bijective f).2 hf; ⟨asIso f⟩⟩

end HQFT
